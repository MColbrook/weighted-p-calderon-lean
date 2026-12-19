module

public import ApproximationRecursion
public import ApproximationCoefficients
public import PeriodicBounds

/-!
# Finite approximation by actual smooth periodic correctors

For every prescribed finite order, the actual nonlinear residual has all
required coefficients canceled on a neighborhood of a prescribed compact
slow set. Coefficients are genuine compactly supported smooth functions,
and the polynomial families are the literal expansions in source (4.1).
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

theorem exists_finite_residual_cancellation
    (J : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hJ : ContDiff ℝ ∞ J)
    (p : ℝ) (hp : 1 < p) (a b : ι) (hab : a ≠ b)
    (hJq : ∀ s, J (euclideanWaveVector p hp a b s) = flux p 1 (euclideanWaveVector p hp a b s))
    (hDJq : ∀ s, fderiv ℝ J (euclideanWaveVector p hp a b s) = fluxDerivative p 1 (euclideanWaveVector p hp a b s))
    (logWeight : EuclideanSpace ℝ ι → ℝ) (hlog : ContDiff ℝ ∞ logWeight)
    (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (M : ℕ) :
    ∃ (d : SmoothProfileCoefficients ι (profilePeriod p)) (U : Set (EuclideanSpace ℝ ι)),
      IsOpen U ∧ K ⊆ U ∧ ∀ k ≤ M, ∀ x ∈ U, ∀ s,
        residualCoefficient J p a b logWeight (finiteAmplitudeFamily d.ell M)
          (finiteAmplitudeFamily d.theta M) (finiteProfileFamily p hp d.corrector M) k (x, s) = 0 := by
  induction M with
  | zero =>
    refine ⟨zeroProfileCoefficients (profilePeriod p), univ, isOpen_univ, subset_univ _, ?_⟩
    intro k hk x hx s
    have hk0 : k = 0 := by omega
    subst k
    change independentNonlinearOperator J p 0 a b logWeight _ _
      (profileFamilyAt (finiteProfileFamily p hp _ 0) 0) (x, s) = 0
    rw [finiteProfileFamily_at_zero]
    exact independentNonlinearOperator_zero_leading_of_agree J p hp a b hab hJq logWeight _ _ x s
  | succ M ih =>
    obtain ⟨d, U, hU, hKU, hcancel⟩ := ih
    let ell := finiteAmplitudeFamily d.ell M
    let theta := finiteAmplitudeFamily d.theta M
    let W := finiteProfileFamily p hp d.corrector M
    have hell : ContDiff ℝ ∞ ell := finiteAmplitudeFamily_contDiff d.ell d.ell_smooth M
    have htheta : ContDiff ℝ ∞ theta := finiteAmplitudeFamily_contDiff d.theta d.theta_smooth M
    have hW : ContDiff ℝ ∞ W := finiteProfileFamily_contDiff p hp d.corrector d.corrector_smooth M
    have hWp : IsFastPeriodicFamily (profilePeriod p) W :=
      finiteProfileFamily_periodic p hp d.corrector d.corrector_periodic M
    have hW0 : profileFamilyAt W 0 = leadingProfile p hp := finiteProfileFamily_at_zero p hp d.corrector M
    let F := residualCoefficient J p a b logWeight ell theta W (M + 1)
    have hF : ContDiff ℝ ∞ F := residualCoefficient_contDiff J hJ p a b logWeight ell theta W
      hlog hell htheta hW (M + 1)
    have hFp : IsFastPeriodic (profilePeriod p) F := residualCoefficient_periodic J hJ p (profilePeriod p)
      a b logWeight ell theta W hlog hell htheta hW hWp (M + 1)
    obtain ⟨e, t, v, V, he, ht, hec, htc, hv, hvc, hvp, hV, hKV, hVU, hsol⟩ :=
      exists_compact_global_cell_transport_triple p hp K U hK hU hKU a b hab F hF.contDiffOn
        (fun x hx => hFp x)
    let dnew := updateProfileCoefficients d M e t v he ht hv hec htc hvc hvp
    have hnewell : finiteAmplitudeFamily dnew.ell (M + 1) = amplitudePerturbation M ell e :=
      finiteAmplitudeFamily_update d.ell M e
    have hnewtheta : finiteAmplitudeFamily dnew.theta (M + 1) = amplitudePerturbation M theta t :=
      finiteAmplitudeFamily_update d.theta M t
    have hnewW : finiteProfileFamily p hp dnew.corrector (M + 1) = profilePerturbation M W v :=
      finiteProfileFamily_update p hp d.corrector M v
    refine ⟨dnew, V, hV, hKV, ?_⟩
    intro k hk x hx s
    rw [hnewell, hnewtheta, hnewW]
    by_cases hkn : k < M + 1
    · rw [residualCoefficient_perturbation_lt J hJ p M k hkn a b logWeight ell theta W e t v
        hlog hell htheta hW he ht hv]
      exact hcancel k (by omega) x (hVU hx) s
    · have hkeq : k = M + 1 := by omega
      subst k
      rw [residualCoefficient_perturbation_self J hJ p hp M a b hab logWeight ell theta W e t v
        hlog hell htheta hW he ht hv hW0 hJq hDJq x s]
      have hode := ((hsol.2 x hx).2.1 s)
      change cellOperator p hp (fun r => v (x, r)) s = -transportFamily p hp a b F e t (x, s) at hode
      change F (x, s) + (cellOperator p hp (fun r => v (x, r)) s + _) = 0
      rw [hode]
      unfold transportFamily transportResidual
      ring

end

end WeightedCalderon.Profile
