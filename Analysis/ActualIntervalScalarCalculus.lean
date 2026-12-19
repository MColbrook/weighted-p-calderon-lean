module
public import ActualIntervalNativeBoundaryData
public import ActualIntervalPFluxPrimitive
public import ActualC1DivergenceCompactTests
/-! Literal one-coordinate derivative, flux, and interval volume identities.
No coefficient/PDE/trace reading is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OneDimensional
open Set MeasureTheory
open WeightedCalderon.WeakProblem
open scoped ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def coordinate : Space 1 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0

theorem coordinate_apply (x : Space 1) : coordinate x=x 0 := rfl

theorem point_contDiff : ContDiff ℝ ∞ point := by
  have h := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm.contDiff (n := ∞)
  convert! h using 1

theorem gradient_scalar_comp_of_hasDerivAt
    (f : ℝ → ℝ) (d : ℝ) (x : Space 1) (hd : HasDerivAt f d (x 0)) :
    gradient (fun y : Space 1 => f (y 0)) x=point d := by
  have hc := coordinate.hasFDerivAt (x := x)
  have hf := (hd.hasFDerivAt.comp x hc).fderiv
  apply PiLp.ext
  intro i
  have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
  subst i
  have he := congrArg (fun L : Space 1 →L[ℝ] ℝ =>
    L (EuclideanSpace.single (0 : Fin 1) 1)) hf
  rw [← inner_gradient_left] at he
  simpa [EuclideanSpace.real_inner_eq_sum,coordinate,point,PDE.partialDeriv,
    EuclideanSpace.basisFun_apply,Function.comp_def] using he

theorem flux_point_eq (p c d : ℝ) :
    flux p (Real.exp c) (point d)=point (scalarFlux p c d) := by
  apply PiLp.ext
  intro i
  have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
  subst i
  simp [flux,point,norm_eq_abs_coord,scalarFlux]

theorem inner_point_eq (j : ℝ) (v : Space 1) :
    ⟪point j,v⟫_ℝ=j*v 0 := by
  simp [EuclideanSpace.real_inner_eq_sum,point]

theorem closure_intervalDomain (a b : ℝ) (hab : a<b) (x : Space 1) :
    x∈closure ((intervalDomain a b hab).carrier : Set (Space 1)) ↔
      a≤x 0 ∧ x 0≤b := by
  have hr : 0<(b-a)/2 := by linarith
  change x∈closure (Metric.ball (point ((a+b)/2)) ((b-a)/2)) ↔ _
  rw [closure_ball _ hr.ne',Metric.mem_closedBall,dist_eq_norm,norm_sub_point,abs_le]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

def coordinateIsometry : Space 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' := by
    intro x
    exact (norm_eq_abs_coord x).symm

theorem volume_intervalDomain (a b : ℝ) (hab : a<b) :
    volume ((intervalDomain a b hab).carrier : Set (Space 1))=
      ENNReal.ofReal (b-a) := by
  have he : ((intervalDomain a b hab).carrier : Set (Space 1))=
      coordinateIsometry ⁻¹' Ioo a b := by
    ext x
    exact mem_intervalDomain a b hab x
  rw [he,coordinateIsometry.measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]

theorem gradient_affineLift (a b A B : ℝ) (x : Space 1) :
    gradient (affineLift a b A B) x=point ((B-A)/(b-a)) := by
  have hd : HasDerivAt (fun t : ℝ => A+((B-A)/(b-a))*(t-a)) ((B-A)/(b-a)) (x 0) := by
    convert! ((hasDerivAt_id (x 0)).sub_const a).const_mul ((B-A)/(b-a)) |>.const_add A using 1 <;> simp
  exact gradient_scalar_comp_of_hasDerivAt _ _ x hd

theorem primitive_lift_constant_flux (p : ℝ) (hp : 1<p)
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (a b A B : ℝ) (x : Space 1) :
    flux p (Real.exp (c (x 0)))
      (gradient (fun y : Space 1 => primitiveSolution p c a b A B (y 0)) x)=
      point (normalizedFlux p (resistance p c a b) A B) := by
  rw [gradient_scalar_comp_of_hasDerivAt _ _ x
    (primitiveSolution_hasDerivAt p c hc a b A B (x 0)),flux_point_eq]
  congr 1
  exact scalarFlux_density_cancel p hp (c (x 0)) _

end WeightedCalderon.OneDimensional
end
