import ClawLabels

open Finset SimpleGraph
open scoped Classical

namespace ClawLabels

abbrev Label {V : Type} (G : SimpleGraph V) (S : Finset V) :=
  V ⊕ (crossing G S).ConnectedComponent

noncomputable def pack {V : Type} {G : SimpleGraph V} {S : Finset V}
    (v : V) (hpos : 0 < (centres G S v).card) (hle : (centres G S v).card ≤ 2) :
    Sym2 (Label G S) :=
  if h : (centres G S v).card = 1 then
    let x : Single G S := ⟨v,h⟩
    s(Sum.inl (tag x), Sum.inr ((crossing G S).connectedComponentMk x))
  else
    let p := (Finset.card_eq_two.mp (show (centres G S v).card = 2 by omega))
    s(Sum.inl p.choose, Sum.inl p.choose_spec.choose)

lemma pack_not_diag {V : Type} {G : SimpleGraph V} {S : Finset V}
    {v : V} (hpos : 0 < (centres G S v).card) (hle : (centres G S v).card ≤ 2) :
    ¬ (pack v hpos hle).IsDiag := by
  unfold pack
  split
  · simp [Sym2.mk_isDiag_iff]
  · rename_i h
    let p := Finset.card_eq_two.mp (show (centres G S v).card = 2 by omega)
    have hne : p.choose ≠ p.choose_spec.choose := p.choose_spec.choose_spec.1
    simpa [p, Sym2.mk_isDiag_iff] using hne

lemma mem_pack_left {V : Type} {G : SimpleGraph V} {S : Finset V}
    {v s : V} (hpos : 0 < (centres G S v).card) (hle : (centres G S v).card ≤ 2) :
    Sum.inl s ∈ pack v hpos hle ↔ s ∈ centres G S v := by
  unfold pack
  split
  · rename_i h
    simp [Sym2.mem_iff, centres_single (⟨v,h⟩ : Single G S)]
  · rename_i h
    let p := Finset.card_eq_two.mp (show (centres G S v).card = 2 by omega)
    change Sum.inl s ∈ s(Sum.inl p.choose, Sum.inl p.choose_spec.choose) ↔
      s ∈ centres G S v
    conv_rhs => rw [p.choose_spec.choose_spec.2]
    simp [Sym2.mem_iff]

lemma mem_pack_right {V : Type} {G : SimpleGraph V} {S : Finset V}
    {v : V} {q : (crossing G S).ConnectedComponent}
    (hpos : 0 < (centres G S v).card) (hle : (centres G S v).card ≤ 2) :
    Sum.inr q ∈ pack v hpos hle ↔
      ∃ h : (centres G S v).card = 1,
        (crossing G S).connectedComponentMk ⟨v,h⟩ = q := by
  unfold pack
  split <;> rename_i h
  · simp [Sym2.mem_iff, h, eq_comm]
  · simp [Sym2.mem_iff, h]

noncomputable def slots {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hc : withoutInducedClaw G) (hs : G.IsMaximumIndepSet S) (v : Fin n) : Sym2 (Label G S) :=
  pack v (Finset.card_pos.mpr (centre_nonempty hs v)) (centre_card_le hc hs.isIndepSet v)

lemma slots_not_diag {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hs : G.IsMaximumIndepSet S) (v : Fin n) :
    ¬ (slots G S hc hs v).IsDiag := pack_not_diag _ _

lemma slots_share {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hc : withoutInducedClaw G) (hs : G.IsMaximumIndepSet S)
    {x y : Fin n} (he : G.Adj x y) :
    ∃ l, l ∈ slots G S hc hs x ∧ l ∈ slots G S hc hs y := by
  classical
  by_cases h : (centres G S x ∩ centres G S y).Nonempty
  · obtain ⟨s, hm⟩ := h
    exact ⟨Sum.inl s, (mem_pack_left _ _).mpr (mem_inter.mp hm).1,
      (mem_pack_left _ _).mpr (mem_inter.mp hm).2⟩
  have hx : (centres G S x).card = 1 := by
    have hpos : 0 < (centres G S x).card := card_pos.mpr (centre_nonempty hs x)
    by_contra hne
    exact h (adjacent_with_two_shares hc hs.isIndepSet he (by omega))
  have hy : (centres G S y).card = 1 := by
    have hpos : 0 < (centres G S y).card := card_pos.mpr (centre_nonempty hs y)
    by_contra hne
    exact h (by simpa only [inter_comm] using
      adjacent_with_two_shares hc hs.isIndepSet he.symm (by omega))
  let x' : Single G S := ⟨x,hx⟩
  let y' : Single G S := ⟨y,hy⟩
  have hn : tag x' ≠ tag y' := fun e =>
    h ⟨tag x', mem_inter.mpr ⟨tag_mem x', e ▸ tag_mem y'⟩⟩
  have hc' := ConnectedComponent.connectedComponentMk_eq_of_adj (G := crossing G S) (show
    (crossing G S).Adj x' y' from ⟨he,hn⟩)
  exact ⟨Sum.inr ((crossing G S).connectedComponentMk x'),
    (mem_pack_right _ _).mpr ⟨hx,rfl⟩,
    (mem_pack_right _ _).mpr ⟨hy,hc'.symm⟩⟩

end ClawLabels
