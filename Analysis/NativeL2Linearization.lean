module
public import NativeL2FluxDifferentiation
public import PDE.Elliptic.Regularity.Quasilinear.Interior.HigherOrder.Linearization
public import PDE.Spaces.Sobolev.Calculus.Composition.Flux.FirstOrder
public import PDE.Spaces.Sobolev.Calculus.Composition.VectorValued.Nemytskii
public import PDE.Spaces.Sobolev.GraphSpace.VectorValued.Components
public import PDE.Analysis.MeasureTheory.Lp.LipschitzSuperposition

/-! True nonlinear H2 linearization with a scalar L2 source on arbitrary open sets.
A C1 globally Lipschitz flux fixing zero constructs its actual H1 rows from
an actual H2 state, without finite measure or a bounded-domain atlas.
The genuine native weak derivative commutation identifies their Jacobian
rows. The original L2 source equation then gives the literal linearized
EVERY-H10 equation with load minus the source paired with a test derivative.
No derivative or H1 certificate is supplied for the scalar source.
Reuse: PDEAtlas Team Apache-2.0, immutable commit
5667695a5658fd715b2b0066e961f33fe056b258, HigherOrder.Flux and
HigherOrder.Linearization actual vector chain rule/Jacobian row proofs.
Their bounded-domain constructor is generalized here by the actual
zero-preserving Lipschitz MemLp theorem; no imported source is edited.
New L2-load assembly: Codex AI, using the attributed
analytic agent's native H1 weak-flux commutation pattern.
This is autonomous centered-flux scope, not yet a general position-dependent
curved-chart equation or original boundary regularity theorem.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal RealInnerProductSpace Sobolev
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

theorem exists_native_H1_zero_preserving_flux_of_H2 (hΩ : IsOpen Ω)
    {A : ℝ^n → ℝ^n} (hA : ContDiff ℝ 1 A) {C : ℝ≥0} (hLip : LipschitzWith C A)
    (hA0 : A 0=0) (W : W^{2,2}(Ω)) :
    ∃ Q : Fin n → H¹(Ω),
      (∀ᵐ x ∂domainMeasure n Ω, ∀ i,
        wkpBaseCoordinateCLM (Q i) x =
          A (∇ (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i) ∧
      ∀ᵐ x ∂domainMeasure n Ω, ∀ i k,
        wkpCoordinateCLM (singleDerivIndex n k) (Q i) x =
          fderiv ℝ A (∇ (lowerOrderCLM (by omega : 1 ≤ 2) W) x)
            (∇ (∂[k] W) x) i := by
  let D : TopologicalSpace.Opens (ℝ^n) := ⟨Ω, hΩ⟩
  let P : W^{1,2}(D; ℝ^n) := VectorValued.ofComponentsCLM (h2FirstDerivativeFamily W)
  let u := lowerOrderCLM (by omega : 1 ≤ 2) W
  have hP : (P.val (baseIndex n 1) : ℝ^n → ℝ^n) =ᵐ[domainMeasure n Ω] ∇ u := by
    filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae
      (Ω := D) (h2FirstDerivativeFamily W) (baseIndex n 1),
      wkpGradientCLM_apply_ae u] with x hx hu
    rw [hx]
    exact PiLp.ext fun j ↦
      (congrArg (fun q : DerivLp n 2 Ω ↦ q x) (h2FirstDerivativeFamily_base W j)).trans
        (hu j).symm
  have hPd (k : Fin n) :
      (P.val (singleDerivIndex n k) : ℝ^n → ℝ^n) =ᵐ[domainMeasure n Ω]
        ∇ (∂[k] W) := by
    filter_upwards [VectorValued.ofComponentsCLM_coordinate_ae
      (Ω := D) (h2FirstDerivativeFamily W) (singleDerivIndex n k),
      wkpGradientCLM_apply_ae (∂[k] W)] with x hx hk
    rw [hx]
    apply PiLp.ext
    intro j
    rw [hk j]
    change W.val (derivativeWordIndex [j] _ (singleDerivIndex n k)) x =
      W.val (derivativeWordIndex [k] _ (singleDerivIndex n j)) x
    rw [derivativeWordIndex_singleDerivIndex_comm (n := n) (m := 2) j k (by norm_num)]
  have hbound (z : ℝ^n) : ‖fderiv ℝ A z‖ ≤ C :=
    norm_fderiv_le_of_lipschitz ℝ hLip
  have hbase : MemLp (fun x ↦ A (P.val (baseIndex n 1) x)) 2 (domainMeasure n D) :=
    hLip.comp_memLp hA0 (Lp.memLp _)
  let R := VectorValued.compositionOfMemLp hA hbound P hbase
  let Q (i : Fin n) : H¹(Ω) := VectorValued.componentCLM i R
  refine ⟨Q, ?_, ?_⟩
  · have hQ := ae_all_iff.mpr fun i ↦
      VectorValued.componentCLM_apply_ae i R (baseIndex n 1)
    filter_upwards [hQ, VectorValued.compositionOfMemLp_base_ae hA hbound P hbase, hP]
      with x hx hR hPx
    intro i
    exact (hx i).trans (congrArg (fun z : ℝ^n ↦ z i) (hR.trans (congrArg A hPx)))
  · have hQ := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
      VectorValued.componentCLM_apply_ae i R (singleDerivIndex n k)
    have hR := ae_all_iff.mpr fun k ↦
      VectorValued.compositionOfMemLp_derivative_ae hA hbound P hbase k
    filter_upwards [hQ, hR, hP, ae_all_iff.mpr hPd] with x hx hRx hPx hPdx
    intro i k
    exact (hx i k).trans (congrArg (fun z : ℝ^n ↦ z i)
      ((hRx k).trans (by rw [hPx, hPdx k])))


theorem native_H2_L2_linearized_divergence_equation
    (hΩ : IsOpen Ω) {A : ℝ^n → ℝ^n} (hA : ContDiff ℝ 1 A)
    {C : ℝ≥0} (hLip : LipschitzWith C A) (hA0 : A 0=0)
    (W : WkpSpaceOn n 2 2 Ω) (q : Fin n → DerivLp n 2 Ω)
    (hq : ∀ᵐ x ∂domainMeasure n Ω,
      A (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x)=Lp.euclideanTuple q x)
    (f : DerivLp n 2 Ω)
    (hweak : ∀ v : H10SpaceOn n Ω,(∑ i,⟪q i,derivCoordCLM i v⟫)=⟪f,baseCoordCLM v⟫)
    (B : Fin n → Fin n → DerivLp n ∞ Ω)
    (hB : ∀ i j,(B i j : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => jacobianMatrix A (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) i j)
    (k : Fin n) (v : H10SpaceOn n Ω) :
    interiorVariableCoeffForm (multiplicationCoefficientOperator B) (partialDerivCLM k W) v=
      -⟪f,derivCoordCLM k v⟫ := by
  obtain ⟨Q,hQ,hDQ⟩ := exists_native_H1_zero_preserving_flux_of_H2 hΩ hA hLip hA0 W
  have hQq (i : Fin n) : wkpBaseCoordinateCLM (Q i)=q i := by
    apply Lp.ext
    filter_upwards [hQ,hq,Lp.euclideanTuple_apply_ae q] with x hx hqx htuple
    exact (hx i).trans ((congrArg (fun z : ℝ^n => z i) hqx).trans (htuple i))
  have hweakQ (w : H10SpaceOn n Ω) :
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i w⟫)=⟪f,baseCoordCLM w⟫ := by
    simpa only [hQq] using hweak w
  let w := partialDerivCLM k W
  let T (i j : Fin n) : DerivLp n 2 Ω :=
    multiplicationCoefficientOperator B i j (wkpCoordinateCLM (singleDerivIndex n j) w)
  have hrow (i : Fin n) : wkpCoordinateCLM (singleDerivIndex n k) (Q i)=∑ j,T i j := by
    apply Lp.ext
    have hT := ae_all_iff.mpr fun j => multiplicationCoefficientOperator_apply_ae B i j
      (wkpCoordinateCLM (singleDerivIndex n j) w)
    filter_upwards [hDQ,ae_all_iff.mpr (hB i),hT,wkpGradientCLM_apply_ae w,
      Lp.coeFn_fun_finsetSum Finset.univ (T i)] with x hDx hBx hTx hwx hsum
    rw [hsum]
    change _=∑ j,T i j x
    rw [hDx i k,← sum_jacobianMatrix_mul (hA.differentiable_one _)]
    exact Finset.sum_congr rfl fun j _ => by rw [hTx j,hBx j,hwx j];rfl
  have hd := native_H1_L2_weak_pairing_differentiated Q f hweakQ k v
  simp only [hrow,sum_inner] at hd
  exact hd

end WeightedCalderon.Extension
