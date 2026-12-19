module

public import NativeH1DivergenceIdentity
public import PDE.Spaces.Sobolev.Approximation.Density.Global
public import PDE.Spaces.Sobolev.Boundary.Trace.HalfSpace.Operator

/-! A genuine natural normal equation from zero tangential flux traces.
The original scalar-L2-load weak equation first identifies the ACTUAL L2
divergence. True H10 transverse flux rows and the stored weak Hessian
symmetry commute the mixed pairings. Actual smooth halfspace H1 density
then gives the normal-derivative equation against EVERY native H1 test,
including tests with nonzero boundary trace. No conormal law, reflected
equation, flux-trace certificate or estimate is assumed in place of it.
The transverse H10 hypotheses are explicit generic inputs here; their
isotropic zero-datum realization and curved/nonconstant-datum treatment
are separate. Reuse attributed PDEAtlas native graph/density proofs and
the actual divergence/mixed-pairing results. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem native_H2_partial_base_eq_lower_derivative {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (V : WkpSpaceOn n 2 2 Ω) (i : Fin n) :
    wkpBaseCoordinateCLM (partialDerivCLM i V)=
      wkpCoordinateCLM (singleDerivIndex n i) (lowerOrderCLM (by omega : 1 ≤ 2) V) := by
  simp only [wkpBaseCoordinateCLM_apply,partialDerivCLM,derivativeWordCLM_apply,
    derivativeWordIndex_baseIndex,wkpCoordinateCLM_apply,lowerOrderCLM_apply,
    DerivIndex.castOrder_singleDerivIndex]
  rfl

theorem native_H2_test_normal_flux_pairing {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) (f : DerivLp n 2 Ω)
    (hQ : ∀ v : H10SpaceOn n Ω,
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ)
    (k : Fin n)
    (hzero : ∀ i : Fin n,i ≠ k → Q i ∈ wkp0SubmoduleOn (n := n) (k := 1) (p := 2) (Ω := Ω))
    (V : WkpSpaceOn n 2 2 Ω) :
    (∑ i,⟪wkpCoordinateCLM (singleDerivIndex n k) (Q i),
      wkpBaseCoordinateCLM (partialDerivCLM i V)⟫_ℝ)=
      -⟪f,wkpBaseCoordinateCLM (partialDerivCLM k V)⟫_ℝ := by
  have hmix (i : Fin n) :
      ⟪wkpCoordinateCLM (singleDerivIndex n k) (Q i),
        wkpBaseCoordinateCLM (partialDerivCLM i V)⟫_ℝ=
      ⟪wkpCoordinateCLM (singleDerivIndex n i) (Q i),
        wkpBaseCoordinateCLM (partialDerivCLM k V)⟫_ℝ := by
    by_cases hi : i=k
    · subst i
      rfl
    · exact native_H10_H2_mixed_pairings_commute ⟨Q i,hzero i hi⟩ V i k
  simp_rw [hmix]
  rw [← sum_inner,native_H1_flux_divergence_eq_neg_load hΩ Q f hQ,inner_neg_left]

theorem native_halfspace_normal_flux_equation_all_H1 {m : ℕ}
    (Q : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (f : DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hQ : ∀ v : H10SpaceOn (m+1) (HalfSpace.upper (m+1)),
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ)
    (hzero : ∀ i : Fin (m+1),i ≠ Fin.last m →
      Q i ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2) (Ω := HalfSpace.upper (m+1)))
    (v : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
    (∑ i,⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i),
      wkpCoordinateCLM (singleDerivIndex (m+1) i) v⟫_ℝ)=
      -⟪f,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) v⟫_ℝ := by
  let L : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) →L[ℝ] ℝ :=
    (∑ i, (innerSL ℝ (wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i))).comp
      (wkpCoordinateCLM (singleDerivIndex (m+1) i)))+
      (innerSL ℝ f).comp (wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)))
  have heval (w : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) :
      L w=(∑ i,⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) (Q i),
        wkpCoordinateCLM (singleDerivIndex (m+1) i) w⟫_ℝ)+
        ⟪f,wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) w⟫_ℝ := by
    simp only [L,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.comp_apply,innerSL_apply_apply]
  have hz : L v=0 := by
    refine (denseRange_globalTestFunctionToUpperH1Linear m).induction_on v
      (isClosed_eq L.continuous continuous_const) ?_
    intro φ
    let V : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)) :=
      mkWkpSpaceOnOfContDiff φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport
    have hV : lowerOrderCLM (by omega : 1 ≤ 2) V=globalTestFunctionToUpperH1Linear m φ := by
      rw [globalTestFunctionToUpperH1Linear_eq_mk]
      apply WkpSpaceOn.ext_of_base_ae (HalfSpace.isOpen_upper (m+1))
      have hleft := mkWkpSpaceOnOfContDiff_apply_ae (k := 2) (p := (2 : ℝ≥0∞))
        (Ω := HalfSpace.upper (m+1)) φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport
        (baseIndex (m+1) 2)
      have hright := mkWkpSpaceOnOfContDiff_apply_ae (k := 1) (p := (2 : ℝ≥0∞))
        (Ω := HalfSpace.upper (m+1)) φ.1.toFun φ.1.contDiff φ.1.hasCompactSupport
        (baseIndex (m+1) 1)
      filter_upwards [hleft,hright] with x hx hy
      exact hx.trans hy.symm
    have ht := native_H2_test_normal_flux_pairing (HalfSpace.isOpen_upper (m+1)) Q f hQ
      (Fin.last m) hzero V
    simp only [native_H2_partial_base_eq_lower_derivative,hV] at ht
    rw [heval]
    linarith
  rw [heval] at hz
  linarith

end WeightedCalderon.CriticalRegularity
