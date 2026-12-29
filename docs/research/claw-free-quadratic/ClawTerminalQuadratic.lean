import Mathlib
import Target
import ClawCube

open SimpleGraph

namespace ClawTerminalQuadratic

def ClawFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v x y z : V, x ≠ y → y ≠ z → x ≠ z →
    G.Adj v x → G.Adj v y → G.Adj v z →
    G.Adj x y ∨ G.Adj y z ∨ G.Adj x z

private theorem line_clawFree {V : Type} (G : SimpleGraph V) : ClawFree G.lineGraph := by
  rintro ⟨⟨a,b⟩, he⟩ x y z hxy hyz hxz hx hy hz
  obtain ⟨_, tx, htx, hx'⟩ := G.lineGraph_adj_iff_exists.mp hx
  obtain ⟨_, ty, hty, hy'⟩ := G.lineGraph_adj_iff_exists.mp hy
  obtain ⟨_, tz, htz, hz'⟩ := G.lineGraph_adj_iff_exists.mp hz
  change tx ∈ s(a,b) at htx
  change ty ∈ s(a,b) at hty
  change tz ∈ s(a,b) at htz
  rcases Sym2.mem_iff.mp htx with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hty with rfl | rfl <;>
    rcases Sym2.mem_iff.mp htz with rfl | rfl
  all_goals
    first
    | exact Or.inl (G.lineGraph_adj_iff_exists.mpr ⟨hxy, _, hx', hy'⟩)
    | exact Or.inr (Or.inl (G.lineGraph_adj_iff_exists.mpr ⟨hyz, _, hy', hz'⟩))
    | exact Or.inr (Or.inr (G.lineGraph_adj_iff_exists.mpr ⟨hxz, _, hx', hz'⟩))

private theorem incident_edge_subtype_ncard {V : Type} (G : SimpleGraph V) (a : V) :
    {e : G.edgeSet | a ∈ (e : Sym2 V)}.ncard = (G.neighborSet a).ncard := by
  classical
  have hi : Subtype.val '' {e : G.edgeSet | a ∈ (e : Sym2 V)} = G.incidenceSet a := by
    ext f
    constructor
    · rintro ⟨e, h, rfl⟩
      exact G.edge_mem_incidenceSet_iff.mpr h
    · intro hf
      exact ⟨⟨f, G.incidenceSet_subset a hf⟩, G.edge_mem_incidenceSet_iff.mp hf, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hi]
  exact Set.ncard_congr' (G.incidenceSetEquivNeighborSet a)

private theorem line_degree {V : Type} [Finite V] (G : SimpleGraph V)
    (D : ℕ) (hreg : ∀ x, (G.neighborSet x).ncard = D) (e : G.edgeSet) :
    (G.lineGraph.neighborSet e).ncard = 2*D-2 := by
  classical
  rcases e with ⟨⟨a,b⟩, he⟩
  let e : G.edgeSet := ⟨s(a,b), he⟩
  let A : Set G.edgeSet := {f | a ∈ (f : Sym2 V)}
  let B : Set G.edgeSet := {f | b ∈ (f : Sym2 V)}
  change (G.lineGraph.neighborSet e).ncard = 2*D-2
  have hA : e ∈ A := Sym2.mem_mk_left _ _
  have hB : e ∈ B := Sym2.mem_mk_right _ _
  have hEq : G.lineGraph.neighborSet e = (A \ {e}) ∪ (B \ {e}) := by
    ext f
    change G.lineGraph.Adj e f ↔ _
    rw [G.lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne,t,ht,hf⟩
      change t ∈ s(a,b) at ht
      rcases Sym2.mem_iff.mp ht with rfl | rfl
      · exact Or.inl ⟨hf, by simpa using hne.symm⟩
      · exact Or.inr ⟨hf, by simpa using hne.symm⟩
    · rintro (⟨ha, hn⟩ | ⟨hb, hn⟩)
      · exact ⟨Ne.symm (by simpa using hn), a, hA, ha⟩
      · exact ⟨Ne.symm (by simpa using hn), b, hB, hb⟩
  have hdisj : Disjoint (A \ {e}) (B \ {e}) := by
    apply Set.disjoint_left.mpr
    intro f ha hb
    have ha' : (f : Sym2 V) ∈ G.incidenceSet a := G.edge_mem_incidenceSet_iff.mpr ha.1
    have hb' : (f : Sym2 V) ∈ G.incidenceSet b := G.edge_mem_incidenceSet_iff.mpr hb.1
    have hadj : G.Adj a b := he
    have hboth : (f : Sym2 V) ∈ G.incidenceSet a ∩ G.incidenceSet b := ⟨ha',hb'⟩
    rw [G.incidenceSet_inter_incidenceSet_of_adj hadj] at hboth
    have heq : f = e := Subtype.ext (by simpa [e] using hboth)
    exact ha.2 (by simp [heq])
  rw [hEq, Set.ncard_union_eq hdisj, Set.ncard_sdiff_singleton_of_mem hA,
    Set.ncard_sdiff_singleton_of_mem hB]
  change {f : G.edgeSet | a ∈ (f : Sym2 V)}.ncard - 1 +
    ({f : G.edgeSet | b ∈ (f : Sym2 V)}.ncard - 1) = 2*D-2
  rw [incident_edge_subtype_ncard, incident_edge_subtype_ncard, hreg a, hreg b]
  omega

def blowup {V : Type} (G : SimpleGraph V) (D : ℕ) : SimpleGraph (V × Fin D) where
  Adj p q := G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
  symm := by
    constructor
    intro p q h
    exact h.elim (fun h => Or.inl h.symm) (fun ⟨h,h'⟩ => Or.inr ⟨h.symm,h'.symm⟩)
  loopless := by
    constructor
    intro p h
    exact h.elim G.irrefl (fun ⟨_,hn⟩ => hn rfl)

private theorem blowup_clawFree {V : Type} {G : SimpleGraph V} {D : ℕ} (hG : ClawFree G) :
    ClawFree (blowup G D) := by
  intro v x y z hxy hyz hxz hx hy hz
  classical
  by_contra hbad
  push Not at hbad
  have distinct {u w : V × Fin D} (hn : u ≠ w) (h : ¬(blowup G D).Adj u w) :
      u.1 ≠ w.1 := by
    intro e
    exact h (Or.inr ⟨e, fun e' => hn (Prod.ext e e')⟩)
  have nearby {u w : V × Fin D} (hu : (blowup G D).Adj v u)
      (hw : (blowup G D).Adj v w) (hn : u.1 ≠ w.1)
      (h : ¬(blowup G D).Adj u w) : G.Adj v.1 u.1 := by
    rcases hu with hu | ⟨hu,_⟩
    · exact hu
    · rcases hw with hw | ⟨hw,_⟩
      · exact False.elim (h (Or.inl (hu ▸ hw)))
      · exact False.elim (hn (hu.symm.trans hw))
  rcases hbad with ⟨h1,h2,h3⟩
  have hxy' := distinct hxy h1
  have hyz' := distinct hyz h2
  have hxz' := distinct hxz h3
  have hx' := nearby hx hy hxy' h1
  have hy' := nearby hy hz hyz' h2
  have hz' := nearby hz hx hxz'.symm (fun h => h3 h.symm)
  rcases hG v.1 x.1 y.1 z.1 hxy' hyz' hxz' hx' hy' hz' with h | h | h
  · exact h1 (Or.inl h)
  · exact h2 (Or.inl h)
  · exact h3 (Or.inl h)

private theorem blowup_degree {V : Type} [Finite V] (G : SimpleGraph V) (D : ℕ)
    (p : V × Fin D) :
    ((blowup G D).neighborSet p).ncard = (G.neighborSet p.1).ncard*D + (D-1) := by
  classical
  let A : Set (V × Fin D) := G.neighborSet p.1 ×ˢ Set.univ
  let B : Set (V × Fin D) := ({p.1} : Set V) ×ˢ ((Set.univ : Set (Fin D)) \ {p.2})
  have hEq : (blowup G D).neighborSet p = A ∪ B := by
    ext q
    change G.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) ↔ q ∈ A ∪ B
    simp [A,B,eq_comm]
  have hdisj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro q hA hB
    have ha : G.Adj p.1 q.1 := hA.1
    have hb : q.1 = p.1 := hB.1
    exact G.irrefl (hb ▸ ha)
  rw [hEq, Set.ncard_union_eq hdisj]
  simp [A,B,Set.ncard_prod]
private def tagGraph {L V : Type} (labels : V → Sym2 L) : SimpleGraph L :=
  SimpleGraph.fromEdgeSet (Set.range labels)

private theorem label_mem_tagGraph {L V : Type} (labels : V → Sym2 L)
    (hpair : ∀ v, ¬ (labels v).IsDiag) (v : V) :
    labels v ∈ (tagGraph labels).edgeSet := by
  rw [tagGraph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨Set.mem_range_self _, hpair v⟩

private theorem tagGraph_degree {L V : Type} [Finite L]
    (labels : V → Sym2 L) (D : ℕ)
    (hsupport : ∀ a, {b : L | ∃ v, labels v = s(a,b)}.ncard ≤ D) (a : L) :
    ((tagGraph labels).neighborSet a).ncard ≤ D := by
  have hs : (tagGraph labels).neighborSet a ⊆ {b : L | ∃ v, labels v = s(a,b)} := by
    intro b hb
    change (SimpleGraph.fromEdgeSet (Set.range labels)).Adj a b at hb
    exact hb.1
  exact Nat.le_trans (Set.ncard_le_ncard hs) (hsupport a)

private noncomputable def fiberEmbed {L V : Type} [Finite V]
    (labels : V → Sym2 L) (M : ℕ)
    (hmult : ∀ t : Sym2 L, {v | labels v = t}.ncard ≤ M) (t : Sym2 L) :
    {v : V // labels v = t} ↪ Fin M := by
  letI : Fintype {v : V // labels v = t} := Fintype.ofFinite _
  let rank := Fintype.equivFin {v : V // labels v = t}
  have ht : Nat.card {v : V // labels v = t} ≤ M := hmult t
  rw [Nat.card_eq_fintype_card] at ht
  exact rank.toEmbedding.trans (Fin.castLEEmb ht)

private def mapEdge {L W : Type} {A : SimpleGraph L} {B : SimpleGraph W}
    (f : L → W) (hf : ∀ x y, A.Adj x y → B.Adj (f x) (f y)) (e : A.edgeSet) :
    B.edgeSet := by
  refine ⟨(e : Sym2 L).map f, ?_⟩
  rcases e with ⟨⟨a,b⟩, he⟩
  exact hf a b he

theorem terminal {n : ℕ} (G : SimpleGraph (Fin n)) (D M : ℕ) (hD : 0 < D) (hM : 0 < M)
    {L : Type} [Finite L] (labels : Fin n → Sym2 L)
    (hpair : ∀ v, ¬ (labels v).IsDiag)
    (hsupport : ∀ a, {b : L | ∃ v, labels v = s(a,b)}.ncard ≤ D)
    (hmult : ∀ t : Sym2 L, {v | labels v = t}.ncard ≤ M)
    (hshare : ∀ {v w}, G.Adj v w → ∃ l, l ∈ labels v ∧ l ∈ labels w) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), withoutInducedClaw H ∧
      (∀ v, (H.neighborSet v).ncard = M*(2*D-1)-1) ∧
      ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ x y, G.Adj x y → H.Adj (f x) (f y) := by
  classical
  let T := tagGraph labels
  obtain ⟨W,hW,K,hreg,f,hfinj,hf⟩ := ClawCube.regular_extension T D
    (tagGraph_degree labels D hsupport)
  let : Finite W := hW
  let edge : Fin n → K.edgeSet :=
    fun v => mapEdge f hf ⟨labels v, label_mem_tagGraph labels hpair v⟩
  let index : Fin n → Fin M :=
    fun v => fiberEmbed labels M hmult (labels v) ⟨v,rfl⟩
  let ι : Fin n → K.edgeSet × Fin M := fun v => (edge v, index v)
  have hinj : Function.Injective ι := by
    intro v w hvw
    have he : edge v = edge w := congrArg Prod.fst hvw
    have he' : labels v = labels w := Sym2.map.injective hfinj (congrArg Subtype.val he)
    have hi : index v = index w := congrArg Prod.snd hvw
    have same : fiberEmbed labels M hmult (labels v) ⟨v,rfl⟩ =
        fiberEmbed labels M hmult (labels v) ⟨w,he'.symm⟩ := by
      have transport (a b : Sym2 L) (hab : a = b) (ha : labels w = a) (hb : labels w = b) :
          fiberEmbed labels M hmult a ⟨w,ha⟩ = fiberEmbed labels M hmult b ⟨w,hb⟩ := by
        subst b
        rfl
      exact hi.trans (transport (labels w) (labels v) he'.symm rfl he'.symm)
    exact congrArg Subtype.val ((fiberEmbed labels M hmult (labels v)).injective same)
  let Host := blowup K.lineGraph M
  have hAdj : ∀ x y, G.Adj x y → Host.Adj (ι x) (ι y) := by
    intro x y ha
    by_cases h : edge x = edge y
    · refine Or.inr ⟨h,?_⟩
      intro hi
      exact ha.ne (hinj (Prod.ext h hi))
    · apply Or.inl
      apply K.lineGraph_adj_iff_exists.mpr
      obtain ⟨l,hl,hr⟩ := hshare ha
      exact ⟨h,f l,Sym2.mem_map.mpr ⟨l,hl,rfl⟩,Sym2.mem_map.mpr ⟨l,hr,rfl⟩⟩
  have hclaw : ClawFree Host := blowup_clawFree (line_clawFree K)
  have hdeg (p : K.edgeSet × Fin M) :
      (Host.neighborSet p).ncard = M*(2*D-1)-1 := by
    unfold Host
    rw [blowup_degree, line_degree K D hreg]
    have h₁ : 2*D-2+1=2*D-1 := by omega
    have h₂ : M-1+1=M := by omega
    have h₃ : (2*D-2)*M + M = M*(2*D-1) := by
      rw [← h₁, Nat.mul_add, Nat.mul_one, Nat.mul_comm M (2*D-2)]
    omega
  let : Fintype (K.edgeSet × Fin M) := Fintype.ofFinite _
  let e := Fintype.equivFin (K.edgeSet × Fin M)
  let H := Host.comap e.symm
  refine ⟨Fintype.card (K.edgeSet × Fin M), H, ?_, ?_, e ∘ ι, e.injective.comp hinj, ?_⟩
  · intro v x y z hxy hyz hxz hx hy hz
    exact hclaw _ _ _ _ (e.symm.injective.ne hxy) (e.symm.injective.ne hyz)
      (e.symm.injective.ne hxz) hx hy hz
  · intro v
    change ((Host.comap e.symm).neighborSet v).ncard = M*(2*D-1)-1
    rw [Host.neighborSet_comap]
    have hs : e.symm ⁻¹' Host.neighborSet (e.symm v) = e '' Host.neighborSet (e.symm v) := by
      ext a
      simp
    rw [hs, Set.ncard_image_of_injective _ e.injective, hdeg]
  · intro x y ha
    change Host.Adj (e.symm (e (ι x))) (e.symm (e (ι y)))
    simpa using hAdj x y ha

end ClawTerminalQuadratic
