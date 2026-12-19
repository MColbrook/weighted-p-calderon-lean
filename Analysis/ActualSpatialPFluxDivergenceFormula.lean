module
public import NoncriticalFluxDifferentiation
/-! The actual spatial divergence of the weighted p-flux, read in literal
coordinate first jets. This is a genuine Frechet chain rule, not a PDE
or differentiability certificate. Existing pointwise p-flux and Mathlib
power/product differentiation are reused. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000

theorem squared_coordinate_power_eq_norm_power {n : ℕ} (p : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n,(v j)^2)^((p-2)/2)=‖v‖^(p-2) := by
  rw [←EuclideanSpace.real_norm_sq_eq,
    ←Real.rpow_natCast_mul (norm_nonneg _) 2]
  congr 1
  norm_num
  ring

theorem actual_spatial_weighted_pflux_divergence {n : ℕ} (p : ℝ)
    (gamma : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (hgamma : DifferentiableAt ℝ gamma x) (hG : DifferentiableAt ℝ G x)
    (hNonzero : G x≠0) :
    PDE.divergence (fun y => flux p (gamma y) (G y)) x =
      (∑ i : Fin n,PDE.partialDeriv i gamma x*
        (∑ j : Fin n,(G x j)^2)^((p-2)/2)*G x i) +
      gamma x*((∑ j : Fin n,(G x j)^2)^((p-2)/2)*
        (∑ i : Fin n,PDE.partialDeriv i G x i) +
        (p-2)*(∑ j : Fin n,(G x j)^2)^((p-2)/2-1)*
          (∑ i : Fin n,∑ j : Fin n,G x i*G x j*PDE.partialDeriv i G x j)) := by
  classical
  let b : ℝ := (p-2)/2
  let s : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ∑ j : Fin n,(G y j)^2
  let L (j : Fin n) := (EuclideanSpace.proj j :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ G x)
  have hGj (j : Fin n) : HasFDerivAt (fun y => G y j) (L j) x :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hG.hasFDerivAt
  have hs : HasFDerivAt s (∑ j : Fin n,(2*G x j) • L j) x := by
    simpa only [s,Nat.reduceSub,pow_one,two_smul,two_mul] using!
      HasFDerivAt.fun_sum (fun j hj => (hGj j).pow 2)
  have hSpos : 0<s x := by
    change 0<∑ j : Fin n,(G x j)^2
    rw [←EuclideanSpace.real_norm_sq_eq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hNonzero)
  have hPow := hs.rpow_const (p := b) (Or.inl hSpos.ne')
  have hFluxEq : (fun y => flux p (gamma y) (G y)) =
      (fun y => (gamma y*(s y)^b) • G y) := by
    funext y
    rw [squared_coordinate_power_eq_norm_power (p := p) (G y)]
    rfl
  rw [hFluxEq]
  have hEach (i : Fin n) :
      PDE.partialDeriv i (fun y => ((gamma y*(s y)^b) • G y) i) x =
        PDE.partialDeriv i gamma x*(s x)^b*G x i +
        gamma x*((s x)^b*PDE.partialDeriv i G x i +
          (2*b)*(s x)^(b-1)*
            (∑ j : Fin n,G x i*G x j*PDE.partialDeriv i G x j)) := by
    have hprod := (hgamma.hasFDerivAt.mul hPow).mul (hGj i)
    change HasFDerivAt (fun y => gamma y*(s y)^b*G y i) _ x at hprod
    change (fderiv ℝ (fun y => gamma y*(s y)^b*G y i) x)
      (EuclideanSpace.single i 1)=_
    rw [hprod.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply,smul_eq_mul]
    change (gamma x*(s x)^b)*PDE.partialDeriv i G x i +
      G x i*(gamma x*(b*(s x)^(b-1)*
        (∑ j : Fin n,(2*G x j)*PDE.partialDeriv i G x j)) +
        (s x)^b*PDE.partialDeriv i gamma x)=_
    have hsum : (∑ j : Fin n,(2*G x j)*PDE.partialDeriv i G x j) =
        2*(∑ j : Fin n,G x j*PDE.partialDeriv i G x j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have htriple : (∑ j : Fin n,G x i*G x j*PDE.partialDeriv i G x j) =
        G x i*(∑ j : Fin n,G x j*PDE.partialDeriv i G x j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hsum,htriple]
    ring
  change (∑ i : Fin n,
    PDE.partialDeriv i (fun y => ((gamma y*(s y)^b) • G y) i) x)=_
  simp_rw [hEach]
  have hb : 2*b=p-2 := by dsimp [b]; ring
  simp only [hb,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  dsimp [b,s]

end WeightedCalderon.HolderBanach
end
