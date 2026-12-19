module
public import FullHolderScalarBanachAlgebra
/-! The operator-algebra norm is an equivalent norm on EVERY bounded Holder
function, not a smaller carrier. All point values and products are literal.
New mathematical proof: Codex AI; Mathlib operator and BCF APIs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
universe u
variable (X : Type u) [MetricSpace X]
local instance planeNormedRing : NormedRing HolderPlaneOperator := inferInstance
local instance planeNormedAlgebra : NormedAlgebra ℝ HolderPlaneOperator := inferInstance

@[reducible] instance holderScalarNormedRing (a : ℝ) : NormedRing (HolderScalar X a) :=
  inferInstance

@[reducible] instance holderScalarNormedAlgebra (a : ℝ) :
    NormedAlgebra ℝ (HolderScalar X a) := inferInstance

theorem holderScalar_difference_equation {a : ℝ} (f : HolderScalar X a)
    (p : HolderOffDiagonal X) :
    (dist p.val.1 p.val.2)^a * (f.val.2 p (0,1)).1 =
      holderScalarValue X f p.val.1-holderScalarValue X f p.val.2 := by
  let c := (dist p.val.1 p.val.2)^a
  have hv : holderEigenvector X a p = (1,0)-c • (0,1) := by
    ext <;> simp [holderEigenvector,c]
  have h := (f.property p).2
  rw [hv,map_sub,map_smul,(f.property p).1] at h
  have hh := congrArg Prod.fst h
  have hh' : f.val.1 p.val.1-c*(f.val.2 p (0,1)).1=f.val.1 p.val.2 := by
    simpa using hh
  change c*(f.val.2 p (0,1)).1=_
  change c*(f.val.2 p (0,1)).1=f.val.1 p.val.1-f.val.1 p.val.2
  linarith

theorem holderScalar_difference_bound {a : ℝ} (f : HolderScalar X a) (x y : X) :
    ‖holderScalarValue X f x-holderScalarValue X f y‖ ≤ ‖f‖*(dist x y)^a := by
  by_cases hxy : x=y
  · subst y
    simp only [sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg a)
  · let p : HolderOffDiagonal X := ⟨(x,y),hxy⟩
    have hq : ‖(f.val.2 p (0,1)).1‖ ≤ ‖f‖ := by
      calc
        _ ≤ ‖f.val.2 p (0,1)‖ := le_max_left _ _
        _ ≤ ‖f.val.2 p‖*‖((0,1) : HolderPlane)‖ := (f.val.2 p).le_opNorm _
        _ = ‖f.val.2 p‖ := by simp
        _ ≤ ‖f.val.2‖ := f.val.2.norm_coe_le_norm p
        _ ≤ ‖f‖ := le_max_right _ _
    rw [←holderScalar_difference_equation X f p,norm_mul,
      Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg dist_nonneg a)]
    exact (mul_le_mul_of_nonneg_left hq
      (Real.rpow_nonneg dist_nonneg a)).trans_eq (mul_comm _ _)

theorem holderScalar_value_injective (a : ℝ) :
    Function.Injective (holderScalarValue X (a := a)) := by
  intro f g h
  apply Subtype.ext
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    exact congrFun h
  · apply BoundedContinuousFunction.ext
    intro p
    have h0 : f.val.2 p (1,0)=g.val.2 p (1,0) := by
      rw [(f.property p).1,(g.property p).1]
      exact congrArg (fun t : ℝ => t • ((1,0) : HolderPlane)) (congrFun h p.val.1)
    have hw : f.val.2 p (holderEigenvector X a p)=
        g.val.2 p (holderEigenvector X a p) := by
      rw [(f.property p).2,(g.property p).2]
      exact congrArg (fun t : ℝ => t • holderEigenvector X a p) (congrFun h p.val.2)
    let c := (dist p.val.1 p.val.2)^a
    have hc : c≠0 := (Real.rpow_pos_of_pos (dist_pos.mpr p.property) a).ne'
    have hv : holderEigenvector X a p=(1,0)-c • (0,1) := by
      ext <;> simp [holderEigenvector,c]
    have he : c • f.val.2 p (0,1)=c • g.val.2 p (0,1) := by
      rw [hv,map_sub,map_smul,map_sub,map_smul,h0] at hw
      exact sub_right_injective hw
    have h1 : f.val.2 p (0,1)=g.val.2 p (0,1) := by
      have hh := congrArg (fun v : HolderPlane => c⁻¹ • v) he
      simpa [smul_smul,inv_mul_cancel₀ hc] using hh
    apply ContinuousLinearMap.ext
    intro v
    have hv' : v=v.1 • ((1,0) : HolderPlane)+v.2 • ((0,1) : HolderPlane) := by
      ext <;> simp
    rw [hv',map_add,map_smul,map_smul,map_add,map_smul,map_smul,h0,h1]

def holderTriangle (a b q : ℝ) : HolderPlaneOperator :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a,0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (q,b)

@[simp] theorem holderTriangle_apply (a b q : ℝ) (v : HolderPlane) :
    holderTriangle a b q v=(a*v.1+q*v.2,b*v.2) := by
  ext <;> simp [holderTriangle,mul_comm]

theorem continuous_holderTriangle {Y : Type*} [TopologicalSpace Y]
    (f g q : Y → ℝ) (hf : Continuous f) (hg : Continuous g) (hq : Continuous q) :
    Continuous (fun y => holderTriangle (f y) (g y) (q y)) := by
  have hfst := (ContinuousLinearMap.smulRightL ℝ HolderPlane HolderPlane
    (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp (hf.prodMk (continuous_const : Continuous (fun _ : Y => (0 : ℝ))))
  have hsnd := (ContinuousLinearMap.smulRightL ℝ HolderPlane HolderPlane
    (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp (hq.prodMk hg)
  convert hfst.add hsnd using 1
  ext y v <;> simp [holderTriangle]

theorem holderTriangle_norm_bound (a b q M : ℝ) (hM : 0≤M)
    (ha : ‖a‖≤M) (hb : ‖b‖≤M) (hq : ‖q‖≤M) :
    ‖holderTriangle a b q‖≤2*M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [holderTriangle_apply,Prod.norm_def]
  apply max_le
  · calc
      ‖a*v.1+q*v.2‖ ≤ ‖a‖*‖v.1‖+‖q‖*‖v.2‖ := by
        simpa [norm_mul] using norm_add_le (a*v.1) (q*v.2)
      _ ≤ M*‖v‖+M*‖v‖ := add_le_add
        (mul_le_mul ha (le_max_left _ _) (norm_nonneg _) hM)
        (mul_le_mul hq (le_max_right _ _) (norm_nonneg _) hM)
      _ = _ := by ring
  · rw [norm_mul]
    calc
      ‖b‖*‖v.2‖ ≤ M*‖v‖ :=
        mul_le_mul hb (le_max_right _ _) (norm_nonneg _) hM
      _ ≤ (2*M)*‖v‖ := by nlinarith [norm_nonneg v]

def holderScalarOfHolder0 {a : ℝ} (f : Holder0 X ℝ a) : HolderScalar X a := by
  let q : HolderOffDiagonal X → HolderPlaneOperator := fun p =>
    holderTriangle (f.val.1 p.val.1) (f.val.1 p.val.2) (f.val.2 p)
  have hq : Continuous q := continuous_holderTriangle _ _ _
    (f.val.1.continuous.comp continuous_subtype_val.fst)
    (f.val.1.continuous.comp continuous_subtype_val.snd) f.val.2.continuous
  have hqb : ∀ p, ‖q p‖≤2*‖f‖ := by
    intro p
    exact holderTriangle_norm_bound _ _ _ _ (norm_nonneg _)
      (holder0_value_bound X ℝ f p.val.1) (holder0_value_bound X ℝ f p.val.2)
      ((f.val.2.norm_coe_le_norm p).trans (le_max_right _ _))
  let Q := BoundedContinuousFunction.ofNormedAddCommGroup q hq (2*‖f‖) hqb
  refine ⟨(f.val.1,Q),?_⟩
  intro p
  constructor
  · simp [Q,q]
  · have he := f.property p
    change (dist p.val.1 p.val.2)^a*f.val.2 p=
      f.val.1 p.val.1-f.val.1 p.val.2 at he
    ext <;> simp [Q,q,holderEigenvector] <;> nlinarith

@[simp] theorem holderScalarOfHolder0_value {a : ℝ} (f : Holder0 X ℝ a) :
    holderScalarValue X (holderScalarOfHolder0 X f)=holder0Value X ℝ f := rfl

theorem exists_holderScalar_iff_full_bounded_holder (a : ℝ) (f : X → ℝ) :
    (∃ F : HolderScalar X a, holderScalarValue X F=f) ↔
      Continuous f ∧ ∃ C : ℝ, 0≤C ∧ (∀ x, ‖f x‖≤C) ∧
        (∀ x y, ‖f x-f y‖≤C*(dist x y)^a) := by
  constructor
  · rintro ⟨F,rfl⟩
    exact ⟨F.val.1.continuous,‖F‖,norm_nonneg F,
      holderScalar_value_bound X F,holderScalar_difference_bound X F⟩
  · intro h
    obtain ⟨F,hF⟩ := (exists_holder0_iff_full_bounded_holder X ℝ a f).2 h
    exact ⟨holderScalarOfHolder0 X F,hF⟩

end WeightedCalderon.HolderBanach
end
