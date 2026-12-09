-- trureturing-ref: dd06a8dfa44d985b88bc969d27ca6029e9092e9c
import Target
import D5.S3.Combinatorics.SpectralGraph.SpiderPowerZeroForcing

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree (Black IsZeroForcing zeroForcingNumber)

private theorem black_iff {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) :
    SpiderConjecture10.Black G S v ↔ Black G S v := by
  constructor
  · intro h
    induction h
    next hv =>
      constructor!
      exact hv
    next _ huw _ ihu ihother => exact .force ihu huw ihother
  · intro h
    induction h
    next hv => exact .seed hv
    next _ huw _ ihu ihother => exact .force ihu huw ihother

private theorem zeroForcingNumber_eq {V : Type*} (G : SimpleGraph V) :
    SpiderConjecture10.zeroForcingNumber G = zeroForcingNumber G := by
  unfold SpiderConjecture10.zeroForcingNumber zeroForcingNumber
  congr 1
  ext n
  change (∃ S : Finset V, S.card = n ∧ ∀ v, SpiderConjecture10.Black G (S : Set V) v) ↔
    (∃ S : Finset V, S.card = n ∧ IsZeroForcing G (S : Set V))
  simp only [IsZeroForcing, black_iff]

theorem wishpool_solution : wishpool_target_prop := by
  intro m k ell hm hk hell
  rw [zeroForcingNumber_eq]
  change zeroForcingNumber
    (D5.S3.Combinatorics.SpectralGraph.SpiderPowerZeroForcing.power m k ell) = (m - 1) * k
  exact D5.S3.Combinatorics.SpectralGraph.SpiderPowerZeroForcing.result m k ell hm hk hell
