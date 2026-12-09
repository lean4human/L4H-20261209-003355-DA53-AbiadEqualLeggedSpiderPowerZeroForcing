import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-- The center is none. A vertex some (a, i) is on leg a at depth i + 1. -/
abbrev SpiderConjecture10.Vertex (m ell : ℕ) := Option (Fin m × Fin ell)

/-- The three distance formulas in the original tree. -/
def SpiderConjecture10.distance {m ell : ℕ} :
    SpiderConjecture10.Vertex m ell → SpiderConjecture10.Vertex m ell → ℕ
  | none, none => 0
  | none, some p => p.2.val + 1
  | some p, none => p.2.val + 1
  | some p, some q =>
    if p.1 = q.1 then Nat.dist p.2.val q.2.val else p.2.val + q.2.val + 2

/-- The ordinary graph power on the original vertices. -/
def SpiderConjecture10.power (m k ell : ℕ) :
    SimpleGraph (SpiderConjecture10.Vertex m ell) where
  Adj u v := u ≠ v ∧ SpiderConjecture10.distance u v ≤ k
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    have hd : SpiderConjecture10.distance v u = SpiderConjecture10.distance u v := by
      cases u with
      | none => cases v <;> rfl
      | some p =>
        cases v with
        | none => rfl
        | some q =>
          by_cases he : p.1 = q.1
          · simp only [SpiderConjecture10.distance, ite_eq_left he, ite_eq_left he.symm]
            exact Nat.dist_comm _ _
          · simp only [SpiderConjecture10.distance, ite_eq_right he, ite_eq_right (Ne.symm he)]
            omega
    simpa [hd] using h.2⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

/-- Closure under the ordinary color change rule. -/
inductive SpiderConjecture10.Black {V : Type*} (G : SimpleGraph V) (S : Set V) : V → Prop
  | seed {v : V} : v ∈ S → SpiderConjecture10.Black G S v
  | force {u w : V} : SpiderConjecture10.Black G S u → G.Adj u w →
      (∀ x : V, G.Adj u x → x ≠ w → SpiderConjecture10.Black G S x) →
      SpiderConjecture10.Black G S w

/-- The minimum size of a set whose black closure contains every vertex. -/
noncomputable def SpiderConjecture10.zeroForcingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧
    ∀ v : V, SpiderConjecture10.Black G (S : Set V) v}

/-- Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker, Conjecture 10. -/
def wishpool_target_prop : Prop :=
  ∀ (m k ell : ℕ), 2 ≤ m → 1 ≤ k → k + 1 ≤ ell →
    SpiderConjecture10.zeroForcingNumber (SpiderConjecture10.power m k ell) = (m - 1) * k
