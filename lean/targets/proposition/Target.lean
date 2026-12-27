import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card

def withoutInducedClaw {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
    G.Adj v x → G.Adj v y → G.Adj v z →
    G.Adj x y ∨ G.Adj y z ∨ G.Adj x z

def exactMaximum {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  (∀ v, (G.neighborSet v).ncard ≤ k) ∧
    (k = 0 ∨ ∃ v, (G.neighborSet v).ncard = k)

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    withoutInducedClaw G → exactMaximum G k →
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m),
      withoutInducedClaw H ∧ (∀ v, (H.neighborSet v).ncard = d) ∧
      ∃ f : Fin n → Fin m, Function.Injective f ∧
        ∀ x y, G.Adj x y → H.Adj (f x) (f y)
