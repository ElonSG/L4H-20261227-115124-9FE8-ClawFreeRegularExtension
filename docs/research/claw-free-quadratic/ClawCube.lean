import Mathlib

/-!
Complete a graph of maximum degree at most d by using one Boolean cube of
copies. This is a simultaneous version of the doubling idea posted by loning
in the topic's public discussion, independently implemented here.
-/

namespace ClawCube

abbrev Bits (d : ℕ) := Fin d → Bool

private def flip {d : ℕ} (word : Bits d) (i : Fin d) : Bits d :=
  Function.update word i (!(word i))

private theorem flip_twice {d : ℕ} (word : Bits d) (i : Fin d) :
    flip (flip word i) i = word := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip]
  · simp [flip, Function.update_of_ne h]

private theorem flip_ne {d : ℕ} (word : Bits d) (i : Fin d) :
    flip word i ≠ word := by
  intro e
  have eq := congrFun e i
  simp [flip] at eq

private theorem flip_injective {d : ℕ} (word : Bits d) :
    Function.Injective (flip word) := by
  intro i j e
  by_contra h
  have eq := congrFun e i
  simp [flip, Function.update_of_ne h] at eq

private noncomputable def remainder {V : Type} (G : SimpleGraph V) (d : ℕ) (v : V) : ℕ :=
  d - (G.neighborSet v).ncard

private def cubeGraph {V : Type} (G : SimpleGraph V) (d : ℕ) : SimpleGraph (Bits d × V) where
  Adj p q :=
    (p.1 = q.1 ∧ G.Adj p.2 q.2) ∨
    (p.2 = q.2 ∧ ∃ i : Fin d, i.val < remainder G d p.2 ∧ q.1 = flip p.1 i)
  symm := by
    constructor
    rintro ⟨u,a⟩ ⟨v,b⟩ (⟨h,ha⟩ | ⟨rfl,i,hi,rfl⟩)
    · exact Or.inl ⟨h.symm,ha.symm⟩
    · exact Or.inr ⟨rfl,i,hi,(flip_twice _ _).symm⟩
  loopless := by
    constructor
    rintro ⟨u,a⟩ (⟨_,h⟩ | ⟨_,i,_,he⟩)
    · exact G.irrefl h
    · exact flip_ne u i he.symm

private theorem cube_degree {V : Type} [Finite V] (G : SimpleGraph V) (d : ℕ)
    (h : ∀ v, (G.neighborSet v).ncard ≤ d) (p : Bits d × V) :
    ((cubeGraph G d).neighborSet p).ncard = d := by
  classical
  let m := remainder G d p.2
  have hm : m ≤ d := Nat.sub_le _ _
  let existing (q : V) := (p.1, q)
  let extra (i : Fin m) := (flip p.1 (Fin.castLE hm i), p.2)
  let A := existing '' G.neighborSet p.2
  let B := extra '' (Set.univ : Set (Fin m))
  have heq : (cubeGraph G d).neighborSet p = A ∪ B := by
    ext q
    constructor
    · rintro (⟨hc,hn⟩ | ⟨hr,i,hi,hc⟩)
      · exact Or.inl ⟨q.2,hn,Prod.ext hc rfl⟩
      · let j : Fin m := ⟨i.val,hi⟩
        exact Or.inr ⟨j,Set.mem_univ _,Prod.ext hc.symm hr⟩
    · rintro (⟨v,hv,rfl⟩ | ⟨i,_,rfl⟩)
      · exact Or.inl ⟨rfl,hv⟩
      · exact Or.inr ⟨rfl,Fin.castLE hm i,i.isLt,rfl⟩
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro q ⟨v,hv,rfl⟩ ⟨i,_,he⟩
    have hvp : v = p.2 := (congrArg Prod.snd he).symm
    exact G.irrefl (hvp ▸ hv)
  have hExisting : Function.Injective existing := fun _ _ e => congrArg Prod.snd e
  have hExtra : Function.Injective extra := by
    intro i j e
    apply Fin.ext
    have eq : Fin.castLE hm i = Fin.castLE hm j := flip_injective p.1 (congrArg Prod.fst e)
    exact congrArg (fun x : Fin d => x.val) eq
  rw [heq, Set.ncard_union_eq hd]
  have hA : A.ncard = (G.neighborSet p.2).ncard := Set.ncard_image_of_injective _ hExisting
  have hB : B.ncard = m := by
    unfold B
    rw [Set.ncard_image_of_injective _ hExtra, Set.ncard_univ, Nat.card_fin]
  rw [hA,hB]
  have := h p.2
  change (G.neighborSet p.2).ncard + (d - (G.neighborSet p.2).ncard) = d
  omega

theorem regular_extension {V : Type} [Finite V] (G : SimpleGraph V)
    (d : ℕ) (h : ∀ v, (G.neighborSet v).ncard ≤ d) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W),
      (∀ w, (H.neighborSet w).ncard = d) ∧
      ∃ f : V → W, Function.Injective f ∧ ∀ x y, G.Adj x y → H.Adj (f x) (f y) := by
  refine ⟨Bits d × V, inferInstance, cubeGraph G d, cube_degree G d h, ?_⟩
  exact ⟨fun x => ((fun _ => false),x), (fun _ _ e => congrArg Prod.snd e),
    fun _ _ he => Or.inl ⟨rfl,he⟩⟩

end ClawCube
