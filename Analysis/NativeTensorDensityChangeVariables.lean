module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Exact support removal and unit-Jacobian subtraction changes of variables for the two scalar integrals in native tensor regularization. The Bochner integral identities hold for arbitrary real functions; no integrability or tensor-density premise is inserted. Codex AI reuses Mathlib Apache-2.0 genuine Haar measure-preserving subtraction. -/
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
variable {n m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin m)

theorem native_tensor_regularization_change_variables
    (P : E × F → ℝ) (ρ : E → ℝ) (σ : F → ℝ) (c : ℝ) (x : E) (y : F) :
    (∫ s : E, ∫ t : F, P (s,t)*c*ρ (x-s)*σ (y-t)) =
      ∫ s : E, ∫ t : F, ρ s*σ t*(c*P (x-s,y-t)) := by
  calc
    _ = ∫ s : E, ∫ t : F, P (x-s,t)*c*ρ s*σ (y-t) := by
      rw [← integral_sub_left_eq_self
        (fun s : E => ∫ t : F, P (s,t)*c*ρ (x-s)*σ (y-t)) (volume : Measure E) x]
      simp only [sub_sub_self]
    _ = ∫ s : E, ∫ t : F, P (x-s,y-t)*c*ρ s*σ t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by
        dsimp only
        rw [← integral_sub_left_eq_self
          (fun t : F => P (x-s,t)*c*ρ s*σ (y-t)) (volume : Measure F) y]
        simp only [sub_sub_self]
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun s => by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by ring

theorem native_tensor_regularization_remove_support_domains
    (P : E × F → ℝ) (ρ : E → ℝ) (σ : F → ℝ) (c : ℝ) (x : E) (y : F)
    (L : Set E) (M : Set F) (hSupp : tsupport P ⊆ L ×ˢ M) :
    (∫ s in L, ∫ t in M, P (s,t)*c*ρ (x-s)*σ (y-t)) =
      ∫ s : E, ∫ t : F, P (s,t)*c*ρ (x-s)*σ (y-t) := by
  have hzR (s : E) (t : F) (ht : t ∉ M) : P (s,t) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (hSupp h).2)
  have hInner (s : E) :
      (∫ t in M, P (s,t)*c*ρ (x-s)*σ (y-t)) =
        ∫ t : F, P (s,t)*c*ρ (x-s)*σ (y-t) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      rw [hzR s t ht,zero_mul,zero_mul,zero_mul])
  simp_rw [hInner]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  have hz (t : F) : P (s,t) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hs (hSupp h).1)
  simp only [hz,zero_mul,integral_zero]

theorem native_tensor_weighted_remove_support_domains
    (P : E × F → ℝ) (ρ : E → ℝ) (σ : F → ℝ) :
    (∫ s in tsupport ρ, ∫ t in tsupport σ, ρ s*σ t*P (s,t)) =
      ∫ s : E, ∫ t : F, ρ s*σ t*P (s,t) := by
  have hInner (s : E) :
      (∫ t in tsupport σ, ρ s*σ t*P (s,t)) = ∫ t : F, ρ s*σ t*P (s,t) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport ht,mul_zero,zero_mul])
  simp_rw [hInner]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  simp only [image_eq_zero_of_notMem_tsupport hs,zero_mul,integral_zero]

end WeightedCalderon.DistributionRegularity
end
