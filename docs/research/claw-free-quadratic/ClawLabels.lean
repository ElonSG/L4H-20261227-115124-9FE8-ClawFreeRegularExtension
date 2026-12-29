import Mathlib
import Target

open Finset SimpleGraph
open scoped Classical

namespace ClawLabels

noncomputable def centres {V : Type} (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter fun s => s = v ∨ G.Adj s v

lemma mem_centres {V : Type} {G : SimpleGraph V} {S : Finset V} {v s : V} :
    s ∈ centres G S v ↔ s ∈ S ∧ (s = v ∨ G.Adj s v) := by
  simp [centres]

lemma centre_self {V : Type} {G : SimpleGraph V} {S : Finset V} {v : V}
    (hv : v ∈ S) (hind : G.IsIndepSet (S : Set V)) :
    centres G S v = {v} := by
  ext s
  rw [mem_centres, mem_singleton]
  constructor
  · rintro ⟨hs, he | ha⟩
    · exact he
    · by_contra hn
      exact hind hs hv hn ha
  · rintro rfl
    exact ⟨hv, Or.inl rfl⟩

lemma centre_nonempty {V : Type} [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hs : G.IsMaximumIndepSet S) (v : V) : (centres G S v).Nonempty := by
  classical
  by_cases hv : v ∈ S
  · exact ⟨v, mem_centres.mpr ⟨hv, Or.inl rfl⟩⟩
  by_contra hn
  have hnone (s : V) (hS : s ∈ S) : ¬G.Adj s v := fun h =>
    hn ⟨s, mem_centres.mpr ⟨hS, Or.inr h⟩⟩
  have hi : G.IsIndepSet (↑(insert v S) : Set V) := by
    rw [G.isIndepSet_iff]
    intro a ha b hb hab
    have ha' : a = v ∨ a ∈ S := mem_insert.mp (show a ∈ insert v S from ha)
    have hb' : b = v ∨ b ∈ S := mem_insert.mp (show b ∈ insert v S from hb)
    rcases ha' with rfl | ha' <;> rcases hb' with rfl | hb'
    · exact (hab rfl).elim
    · exact fun h => hnone _ hb' h.symm
    · exact hnone _ ha'
    · exact hs.isIndepSet ha' hb' hab
  have hc := hs.maximum _ hi
  rw [card_insert_of_notMem hv] at hc
  omega

lemma centre_card_le {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hind : G.IsIndepSet (S : Set (Fin n))) (v : Fin n) :
    (centres G S v).card ≤ 2 := by
  by_cases hv : v ∈ S
  · rw [centre_self hv hind]
    simp
  by_contra! hn
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
    Finset.two_lt_card.mp hn
  obtain ⟨hxS,hxa⟩ := mem_centres.mp hx
  obtain ⟨hyS,hya⟩ := mem_centres.mp hy
  obtain ⟨hzS,hza⟩ := mem_centres.mp hz
  have xadj : G.Adj v x := (hxa.resolve_left (fun e => hv (e ▸ hxS))).symm
  have yadj : G.Adj v y := (hya.resolve_left (fun e => hv (e ▸ hyS))).symm
  have zadj : G.Adj v z := (hza.resolve_left (fun e => hv (e ▸ hzS))).symm
  rcases hc v x y z hxy hyz hxz xadj yadj zadj with h | h | h
  · exact hind hxS hyS hxy h
  · exact hind hyS hzS hyz h
  · exact hind hxS hzS hxz h

lemma adjacent_with_two_shares {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hind : G.IsIndepSet (S : Set (Fin n)))
    {x y : Fin n} (hxy : G.Adj x y) (hsize : 2 ≤ (centres G S x).card) :
    (centres G S x ∩ centres G S y).Nonempty := by
  classical
  by_cases hxS : x ∈ S
  · rw [centre_self hxS hind] at hsize
    simp at hsize
  by_contra h
  have hyS : y ∉ S := fun hyS =>
    h ⟨y, mem_inter.mpr ⟨mem_centres.mpr ⟨hyS, Or.inr hxy.symm⟩,
      mem_centres.mpr ⟨hyS, Or.inl rfl⟩⟩⟩
  obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp (by omega : 1 < (centres G S x).card)
  obtain ⟨hsS,hsa⟩ := mem_centres.mp hs
  obtain ⟨htS,hta⟩ := mem_centres.mp ht
  have hsx : G.Adj x s := (hsa.resolve_left (fun e => hxS (e ▸ hsS))).symm
  have htx : G.Adj x t := (hta.resolve_left (fun e => hxS (e ▸ htS))).symm
  have hsy : s ≠ y := fun he => hyS (he ▸ hsS)
  have hty : t ≠ y := fun he => hyS (he ▸ htS)
  rcases hc x s t y hst hty hsy hsx htx hxy with e | e | e
  · exact hind hsS htS hst e
  · exact h ⟨t, mem_inter.mpr ⟨ht, mem_centres.mpr ⟨htS, Or.inr e⟩⟩⟩
  · exact h ⟨s, mem_inter.mpr ⟨hs, mem_centres.mpr ⟨hsS, Or.inr e⟩⟩⟩

abbrev Single {V : Type} (G : SimpleGraph V) (S : Finset V) :=
  {v : V // (centres G S v).card = 1}

noncomputable def tag {V : Type} {G : SimpleGraph V} {S : Finset V} (x : Single G S) : V :=
  (Finset.card_eq_one.mp x.property).choose

lemma centres_single {V : Type} {G : SimpleGraph V} {S : Finset V} (x : Single G S) :
    centres G S x.val = {tag x} := (Finset.card_eq_one.mp x.property).choose_spec

lemma tag_mem {V : Type} {G : SimpleGraph V} {S : Finset V} (x : Single G S) :
    tag x ∈ centres G S x.val := by rw [centres_single]; simp

def crossing {V : Type} (G : SimpleGraph V) (S : Finset V) : SimpleGraph (Single G S) where
  Adj x y := G.Adj x.val y.val ∧ tag x ≠ tag y
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

lemma crossing_not_centre {V : Type} {G : SimpleGraph V} {S : Finset V}
    {x y : Single G S} (h : (crossing G S).Adj x y)
    (hind : G.IsIndepSet (S : Set V)) : x.val ∉ S := by
  intro hx
  have ex : tag x = x.val := by
    have hs := tag_mem x
    rwa [centre_self hx hind, mem_singleton] at hs
  have hy : x.val ∈ centres G S y.val := mem_centres.mpr ⟨hx, Or.inr h.1⟩
  rw [centres_single, mem_singleton] at hy
  exact h.2 (ex.trans hy)

lemma crossing_shortcut {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hind : G.IsIndepSet (S : Set (Fin n)))
    {x y z : Single G S} (hxy : (crossing G S).Adj x y) (hyz : (crossing G S).Adj y z)
    (hn : tag x ≠ tag z) : (crossing G S).Adj x z := by
  have hx := crossing_not_centre hxy hind
  have hy := crossing_not_centre hxy.symm hind
  have hz := crossing_not_centre hyz.symm hind
  have hyS := (mem_centres.mp (tag_mem y)).1
  have hyadj : G.Adj y.val (tag y) := by
    rcases (mem_centres.mp (tag_mem y)).2 with e | e
    · exact (hy (e ▸ hyS)).elim
    · exact e.symm
  have hxne : x.val ≠ tag y := fun e => hx (e ▸ hyS)
  have hzne : z.val ≠ tag y := fun e => hz (e ▸ hyS)
  have hxs : ¬G.Adj x.val (tag y) := fun e => by
    have he : tag y ∈ centres G S x.val := mem_centres.mpr ⟨hyS, Or.inr e.symm⟩
    rw [centres_single, mem_singleton] at he
    exact hxy.2 he.symm
  have hzs : ¬G.Adj z.val (tag y) := fun e => by
    have he : tag y ∈ centres G S z.val := mem_centres.mpr ⟨hyS, Or.inr e.symm⟩
    rw [centres_single, mem_singleton] at he
    exact hyz.2 he
  have hxz : x.val ≠ z.val := fun e => hn (congrArg tag (Subtype.ext e))
  have hadj := hc y.val x.val z.val (tag y) hxz hzne hxne hxy.1.symm hyz.1 hyadj
  exact ⟨hadj.resolve_right (fun h => h.elim hzs hxs), hn⟩

lemma reachable_tag {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hind : G.IsIndepSet (S : Set (Fin n)))
    {x z : Single G S} (hr : (crossing G S).Reachable x z) :
    tag z = tag x ∨ ∃ y, (crossing G S).Adj x y ∧ tag z = tag y := by
  obtain ⟨walk⟩ := hr
  induction walk with
  | nil => exact Or.inl rfl
  | @cons x y z hxy tail ih =>
    rcases ih with he | ⟨w, hyw, he⟩
    · exact Or.inr ⟨y,hxy,he⟩
    · by_cases h : tag z = tag x
      · exact Or.inl h
      · exact Or.inr ⟨w, crossing_shortcut hc hind hxy hyw (fun e => h (he.trans e.symm)), he⟩

end ClawLabels
