import ClawPairing

open Finset SimpleGraph
open scoped Classical

namespace ClawLabels

private theorem slots_have_centre {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hs : G.IsMaximumIndepSet S) (v : Fin n) :
    ∃ s : Fin n, Sum.inl s ∈ slots G S hc hs v := by
  obtain ⟨s, hm⟩ := centre_nonempty hs v
  exact ⟨s, (mem_pack_left _ _).mpr hm⟩

private theorem centre_incidence_bound {n k : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hs : G.IsMaximumIndepSet S)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ k) (s : Fin n) :
    {v | Sum.inl s ∈ slots G S hc hs v}.ncard ≤ k + 1 := by
  classical
  calc
    _ ≤ (insert s (G.neighborSet s)).ncard := by
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro v hv
      obtain ⟨_, e | ha⟩ := mem_centres.mp ((mem_pack_left _ _).mp hv)
      · exact Or.inl e.symm
      · exact Or.inr ha
    _ = (G.neighborSet s).ncard + 1 := Set.ncard_insert_of_notMem G.irrefl
    _ ≤ k + 1 := Nat.add_le_add_right (hdeg s) _

private theorem support_centre_bound {n k : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hs : G.IsMaximumIndepSet S)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ k) (s : Fin n) :
    {b : Label G S | ∃ v, slots G S hc hs v = s(Sum.inl s,b)}.ncard ≤ k + 1 := by
  let A := {b : Label G S | ∃ v, slots G S hc hs v = s(Sum.inl s,b)}
  let B := {v : Fin n | Sum.inl s ∈ slots G S hc hs v}
  let edge (b : Label G S) := s(Sum.inl s,b)
  have hinj : Function.Injective edge := fun _ _ h => Sym2.congr_right.mp h
  have hsub : edge '' A ⊆ (slots G S hc hs) '' B := by
    rintro _ ⟨b, ⟨v, hv⟩, rfl⟩
    have hm : Sum.inl s ∈ slots G S hc hs v := hv.symm ▸ Sym2.mem_mk_left _ _
    exact ⟨v, hm, hv⟩
  calc
    A.ncard = (edge '' A).ncard := (Set.ncard_image_of_injective A hinj).symm
    _ ≤ ((slots G S hc hs) '' B).ncard := Set.ncard_le_ncard hsub
    _ ≤ B.ncard := Set.ncard_image_le
    _ ≤ k + 1 := centre_incidence_bound hc hs hdeg s

private def closeCentres {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (x : Single G S) : Set (Fin n) :=
  insert (tag x) (tag '' (crossing G S).neighborSet x)

private theorem closeCentres_bound {n k : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ k) (x : Single G S) :
    (closeCentres x).ncard ≤ k + 1 := by
  classical
  let N := (crossing G S).neighborSet x
  have hsub : Subtype.val '' N ⊆ G.neighborSet x.val := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy.1
  calc
    (closeCentres x).ncard ≤ (tag '' N).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ N.ncard + 1 := Nat.add_le_add_right Set.ncard_image_le _
    _ = (Subtype.val '' N).ncard + 1 := by rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    _ ≤ (G.neighborSet x.val).ncard + 1 := Nat.add_le_add_right (Set.ncard_le_ncard hsub) _
    _ ≤ k + 1 := Nat.add_le_add_right (hdeg x.val) _

private theorem support_component_bound {n k : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hs : G.IsMaximumIndepSet S)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ k) (q : (crossing G S).ConnectedComponent) :
    {b : Label G S | ∃ v, slots G S hc hs v = s(Sum.inr q,b)}.ncard ≤ k + 1 := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep q
  let q := (crossing G S).connectedComponentMk x
  have hsub : {b : Label G S | ∃ v, slots G S hc hs v = s(Sum.inr q,b)} ⊆
      Sum.inl '' closeCentres x := by
    rintro b ⟨v, hv⟩
    have hq : Sum.inr q ∈ slots G S hc hs v := hv.symm ▸ Sym2.mem_mk_left _ _
    obtain ⟨hcard, hcomp⟩ := (mem_pack_right _ _).mp hq
    let z : Single G S := ⟨v,hcard⟩
    have hr : (crossing G S).Reachable x z := ConnectedComponent.eq.mp hcomp.symm
    obtain ⟨t, ht⟩ := slots_have_centre hc hs v
    have ht' : t ∈ centres G S v := (mem_pack_left _ _).mp ht
    have htag : t = tag z := by
      change t ∈ centres G S z.val at ht'
      rwa [centres_single, Finset.mem_singleton] at ht'
    rw [hv, Sym2.mem_iff] at ht
    have hb : Sum.inl t = b := ht.resolve_left (by simp)
    refine ⟨t, ?_, hb⟩
    rw [htag]
    rcases reachable_tag hc hs.isIndepSet hr with h | ⟨y, hy, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, he.symm⟩
  calc
    _ ≤ (Sum.inl '' closeCentres x : Set (Label G S)).ncard := Set.ncard_le_ncard hsub
    _ = (closeCentres x).ncard := Set.ncard_image_of_injective _ Sum.inl_injective
    _ ≤ k + 1 := closeCentres_bound hdeg x

private theorem slots_centre_unique {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hs : G.IsMaximumIndepSet S) {s v : Fin n}
    (hS : s ∈ S) (he : slots G S hc hs v = slots G S hc hs s) : v = s := by
  have hcard : (centres G S s).card = 1 := by simp [centre_self hS hs.isIndepSet]
  let x : Single G S := ⟨s,hcard⟩
  have hm : Sum.inr ((crossing G S).connectedComponentMk x) ∈ slots G S hc hs s :=
    (mem_pack_right _ _).mpr ⟨hcard, rfl⟩
  obtain ⟨hv, hcEq⟩ := (mem_pack_right _ _).mp (he.symm ▸ hm)
  let y : Single G S := ⟨v,hv⟩
  have hr : (crossing G S).Reachable x y := ConnectedComponent.eq.mp hcEq.symm
  have hxy : x = y := by
    by_contra hne
    obtain ⟨z, hz⟩ := hr.nonempty_neighborSet_left hne
    exact crossing_not_centre hz hs.isIndepSet hS
  exact congrArg Subtype.val hxy.symm

private theorem slot_multiplicity_bound {n k : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hs : G.IsMaximumIndepSet S)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ k) (e : Sym2 (Label G S)) :
    {v | slots G S hc hs v = e}.ncard ≤ max k 1 := by
  classical
  let fibre := {v | slots G S hc hs v = e}
  by_cases hn : fibre.Nonempty
  · obtain ⟨w, hw⟩ := hn
    obtain ⟨s, hm⟩ := slots_have_centre hc hs w
    have hS := (mem_centres.mp ((mem_pack_left _ _).mp hm)).1
    have hmem : Sum.inl s ∈ e := hw ▸ hm
    by_cases he : slots G S hc hs s = e
    · have hsub : fibre ⊆ ({s} : Set (Fin n)) := by
        intro v hv
        exact slots_centre_unique hc hs hS (hv.trans he.symm)
      exact (Set.ncard_le_ncard hsub).trans (by simp)
    · have hsub : fibre ⊆ G.neighborSet s := by
        intro v hv
        have hp : Sum.inl s ∈ slots G S hc hs v := hv.symm ▸ hmem
        have hp' := (mem_centres.mp ((mem_pack_left _ _).mp hp)).2
        exact hp'.resolve_left (fun h => he (h ▸ hv))
      exact (Set.ncard_le_ncard hsub).trans ((hdeg s).trans (le_max_left _ _))
  · change fibre.ncard ≤ max k 1
    rw [Set.not_nonempty_iff_eq_empty.mp hn]
    simp

theorem finite_labels_quadratic {n k : ℕ} (G : SimpleGraph (Fin n))
    (hc : withoutInducedClaw G) (hdeg : ∀ v, (G.neighborSet v).ncard ≤ k) :
    ∃ (L : Type) (_ : Finite L) (labels : Fin n → Sym2 L),
      (∀ v, ¬ (labels v).IsDiag) ∧
      (∀ a, {b : L | ∃ v, labels v = s(a,b)}.ncard ≤ k + 1) ∧
      (∀ e : Sym2 L, {v | labels v = e}.ncard ≤ max k 1) ∧
      ∀ {v w}, G.Adj v w → ∃ l, l ∈ labels v ∧ l ∈ labels w := by
  obtain ⟨S, hs⟩ := G.maximumIndepSet_exists
  refine ⟨Label G S, inferInstance, slots G S hc hs, slots_not_diag hc hs,
    ?_, slot_multiplicity_bound hc hs hdeg, ?_⟩
  · intro a
    cases a with
    | inl s => exact support_centre_bound hc hs hdeg s
    | inr q => exact support_component_bound hc hs hdeg q
  · intro v w h
    exact slots_share hc hs h

end ClawLabels
