module
public import ActualSmoothDomainPrescribedGradientSubsetHolder
public import ActualNormalHessianHolderArithmetic
import Mathlib.Tactic
/-! Literal second-coordinate chain fields preserve the SAME Holder exponent.
The unknown chart gradient/Hessian are only Holder on the actual image room.
Every map/coefficient/value budget is derived on a genuine containing compact
convex geometry room; the physical working set itself need NOT be convex.
No derivative of the unknown Holder top field or ambient C2 reading is input.
Codex AI, reusing Physical's actual subset pullback and bounded products. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Metric
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_hessian_coordinate_holder_transport
    (K0 K S : Set E) (hK0 : IsCompact K0) (hConv : Convex ℝ K0)
    (hK : IsCompact K) (hKK0 : K⊆K0) (hS : IsCompact S)
    (T : E→E) (hT : ContDiffOn ℝ 1 T K0) (hMap : MapsTo T K S)
    (A : Fin n→Fin n→E→ℝ) (DA : Fin n→Fin n→Fin n→E→ℝ)
    (hA : ∀ k i,ContDiffOn ℝ 1 (A k i) K0)
    (hDA : ∀ j k i,ContDiffOn ℝ 1 (DA j k i) K0)
    (G : Fin n→E→ℝ) (H : Fin n→Fin n→E→ℝ)
    {Cg Ch γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hG : ∀ k,HolderOnWith Cg γ (G k) S)
    (hH : ∀ k l,HolderOnWith Ch γ (H k l) S) :
    ∃ C : ℝ≥0,∀ i j,HolderOnWith C γ
      (fun x => (∑ k,DA j k i x*G k (T x))+
        ∑ k,A k i x*(∑ l,A l j x*H k l (T x))) K := by
  classical
  have hInner (k : Fin n) :
      ∃ C : ℝ≥0,∀ j,HolderOnWith C γ
        (fun x => ∑ l,A l j x*H k l (T x)) K :=
    exists_actual_holder_matrix_pullback_on_subset K0 K S hK0 hConv hKK0 hS
      T hT hMap (fun j l => A l j) (fun j l => hA l j) (H k)
      hγ0 hγ1 (hH k)
  choose Ci hCi using hInner
  let R (k j : Fin n) (x : E) := ∑ l,A l j x*H k l (T x)
  let Cr : ℝ≥0 := ∑ k,Ci k
  have hR (k j : Fin n) : HolderOnWith Cr γ (R k j) K := by
    apply (hCi k j).mono_const
    exact Finset.single_le_sum (fun k hk => (by positivity : (0 : ℝ≥0)≤Ci k))
      (Finset.mem_univ k)
  have hSecond (j : Fin n) :
      ∃ C : ℝ≥0,∀ i,HolderOnWith C γ
        (fun x => ∑ k,A k i x*R k j x) K :=
    exists_actual_holder_matrix_pullback_on_subset K0 K K hK0 hConv hKK0 hK
      (id : E→E) contDiffOn_id (fun x hx => hx)
      (fun i k => A k i) (fun i k => hA k i) (fun k => R k j)
      hγ0 hγ1 (fun k => hR k j)
  have hFirst (j : Fin n) :
      ∃ C : ℝ≥0,∀ i,HolderOnWith C γ
        (fun x => ∑ k,DA j k i x*G k (T x)) K :=
    exists_actual_holder_matrix_pullback_on_subset K0 K S hK0 hConv hKK0 hS
      T hT hMap (fun i k => DA j k i) (fun i k => hDA j k i) G hγ0 hγ1 hG
  choose C1 hC1 using hFirst
  choose C2 hC2 using hSecond
  let C : ℝ≥0 := ∑ j,(C1 j+C2 j)
  refine ⟨C,?_⟩
  intro i j
  have hAdd := actual_normal_hessian_holder_add K
    (fun x => ∑ k,DA j k i x*G k (T x))
    (fun x => ∑ k,A k i x*R k j x) (hC1 j i) (hC2 j i)
  apply hAdd.mono_const
  exact Finset.single_le_sum
    (fun j hj => (by positivity : (0 : ℝ≥0)≤C1 j+C2 j)) (Finset.mem_univ j)
end WeightedCalderon.CriticalRegularity
