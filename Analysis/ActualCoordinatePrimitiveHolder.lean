module
public import ActualCoordinatePrimitiveGeometry
public import HolderDerivativeComposition
import Mathlib.Tactic
/-! A literal scalar coordinate primitive preserves the prescribed Holder
exponent on bounded sets whose coordinate segments stay in the given source
room. The integral and all geometric norm bounds are actual constructions.
This is a conditional local analytic helper, not a Schauder certificate.
Mathlib real powers/integral norm and reviewed coordinate geometry reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric SobolevSpace.Slices
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

theorem actualCoordinatePrimitive_holderOn
    (i : Fin (m+1)) (f : E→ℝ) (hf : Continuous f)
    (S W : Set E) {K γ : ℝ≥0} (hγ : γ≤1) {R B D : ℝ}
    (hR : 0≤R) (hB : 0≤B) (hD : 1≤D)
    (hHeight : ∀ x∈S,‖x i‖≤R)
    (hDiam : ∀ x∈S,∀ y∈S,dist x y≤D)
    (hSegment : ∀ x∈S,∀ s∈Icc (0:ℝ) 1,actualCoordinateScale i s x∈W)
    (hHolder : HolderOnWith K γ f W) (hBound : ∀ x∈W,‖f x‖≤B) :
    HolderOnWith (Real.toNNReal (R*(K : ℝ)*(2:ℝ)^(γ : ℝ)+B*D)) γ
      (actualCoordinatePrimitive i f) S := by
  have hC : 0≤R*(K : ℝ)*(2:ℝ)^(γ : ℝ)+B*D := by positivity
  have hCont (x : E) : Continuous (fun s : ℝ => f (actualCoordinateScale i s x)) :=
    hf.comp ((coordinateContinuousLinearEquiv i).symm.continuous.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const)))
  have hMem {s : ℝ} (hs : s∈uIoc (0:ℝ) 1) : s∈Icc (0:ℝ) 1 := by
    have hh : 0<s ∧ s≤1 := by simpa only [uIoc_of_le (by norm_num : (0:ℝ)≤1),mem_Ioc] using hs
    exact ⟨hh.1.le,hh.2⟩
  have hIntBound (x : E) (hx : x∈S) :
      ‖∫ s in (0:ℝ)..1,f (actualCoordinateScale i s x)‖≤B := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := (1:ℝ))
      (fun s hs => hBound _ (hSegment x hx s (hMem hs)))
    simpa only [sub_zero,abs_one,mul_one] using hh
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  let d := dist x y
  have hd : 0≤d := dist_nonneg
  have hDPower : d≤D*d^(γ : ℝ) := by
    by_cases hSmall : d≤1
    · have hh := Real.self_le_rpow_of_le_one hd hSmall (by exact_mod_cast hγ)
      exact hh.trans (le_mul_of_one_le_left (Real.rpow_nonneg hd _) hD)
    · have hh := Real.one_le_rpow (le_of_not_ge hSmall) γ.coe_nonneg
      exact (hDiam x hx y hy).trans (le_mul_of_one_le_right (by linarith only [hD]) hh)
  have hDiff :
      ‖(∫ s in (0:ℝ)..1,f (actualCoordinateScale i s x))-
        (∫ s in (0:ℝ)..1,f (actualCoordinateScale i s y))‖ ≤
      (K : ℝ)*(2:ℝ)^(γ : ℝ)*d^(γ : ℝ) := by
    rw [←intervalIntegral.integral_sub
      ((hCont x).intervalIntegrable 0 1) ((hCont y).intervalIntegrable 0 1)]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := (1:ℝ)) (C := (K : ℝ)*(2:ℝ)^(γ : ℝ)*d^(γ : ℝ))
      (f := fun s => f (actualCoordinateScale i s x)-f (actualCoordinateScale i s y))
      (by
        intro s hs
        have hs' := hMem hs
        have hFirst : ‖f (actualCoordinateScale i s x)-f (actualCoordinateScale i s y)‖≤
            (K : ℝ)*dist (actualCoordinateScale i s x) (actualCoordinateScale i s y)^(γ : ℝ) := by
          simpa only [dist_eq_norm] using
            hHolder.dist_le (hSegment x hx s hs') (hSegment y hy s hs')
        have hScale := actualCoordinateScale_dist_le i hs' x y
        have he := hFirst.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow dist_nonneg hScale γ.coe_nonneg) K.coe_nonneg)
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) dist_nonneg] at he
        exact he.trans_eq (by dsimp only [d]; ring))
    simpa only [sub_zero,abs_one,mul_one] using hh
  let Ix := ∫ s in (0:ℝ)..1,f (actualCoordinateScale i s x)
  let Iy := ∫ s in (0:ℝ)..1,f (actualCoordinateScale i s y)
  have hCoord : ‖x i-y i‖≤d := by
    simpa only [PiLp.sub_apply,dist_eq_norm,d] using PiLp.norm_apply_le (x-y) i
  have hNorm :
      ‖actualCoordinatePrimitive i f x-actualCoordinatePrimitive i f y‖≤
        (R*(K : ℝ)*(2:ℝ)^(γ : ℝ)+B*D)*d^(γ : ℝ) := by
    rw [actualCoordinatePrimitive_unit_formula i f x,actualCoordinatePrimitive_unit_formula i f y]
    change ‖x i*Ix-y i*Iy‖≤_
    rw [show x i*Ix-y i*Iy=x i*(Ix-Iy)+(x i-y i)*Iy by ring]
    calc
      _ ≤ ‖x i*(Ix-Iy)‖+‖(x i-y i)*Iy‖ := norm_add_le _ _
      _ = ‖x i‖*‖Ix-Iy‖+‖x i-y i‖*‖Iy‖ := by rw [norm_mul,norm_mul]
      _ ≤ R*((K : ℝ)*(2:ℝ)^(γ : ℝ)*d^(γ : ℝ))+d*B :=
        add_le_add (mul_le_mul (hHeight x hx) hDiff (norm_nonneg _) hR)
          (mul_le_mul hCoord (hIntBound y hy) (norm_nonneg _) hd)
      _ ≤ R*((K : ℝ)*(2:ℝ)^(γ : ℝ)*d^(γ : ℝ))+(D*d^(γ : ℝ))*B :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hDPower hB)
      _ = _ := by ring
  rw [Real.coe_toNNReal _ hC]
  exact hNorm

end WeightedCalderon.CriticalRegularity
