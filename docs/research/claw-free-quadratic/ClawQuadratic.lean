import Target
import ClawBounds
import ClawTerminalQuadratic

theorem ClawQuadratic.extension {n k : ℕ} (G : SimpleGraph (Fin n))
    (hclaw : withoutInducedClaw G) (hdeg : ∀ v, (G.neighborSet v).ncard ≤ k) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), withoutInducedClaw H ∧
      (∀ v, (H.neighborSet v).ncard = max k 1 * (2 * (k + 1) - 1) - 1) ∧
      ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ x y, G.Adj x y → H.Adj (f x) (f y) := by
  obtain ⟨L, hL, labels, hpair, hsupport, hmult, hshare⟩ :=
    ClawLabels.finite_labels_quadratic G hclaw hdeg
  let : Finite L := hL
  have hM : 0 < max k 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1)
  exact ClawTerminalQuadratic.terminal G (k + 1) (max k 1) (Nat.succ_pos k) hM
    labels hpair hsupport hmult hshare
