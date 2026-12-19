module
public import PDE.Spaces.Sobolev.Extension.HalfSpace.Reflection.HigherOrder.ClassicalJets
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Genuine finite-order scalar extension from ACTUAL relative ContDiffOn k
on the closed coordinate upper halfspace. Induction extends the actual
fderivWithin coordinate readings, assembles a real globally Ck first derivative,
and the pinned finite weighted-reflection theorem constructs the SCALAR Ck+1
extension with its actual derivative. Scalar Tietze is used ONLY at order0;
no vector extension is asserted to be a scalar jet. No ambient regularity,
higher derivative, jet compatibility or extension certificate is an input.
Codex AI; PDEAtlas Team Apache-2.0 finite reflection
and Mathlib Tietze/ContDiff/Riesz-basis proofs reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter Metric
open SobolevSpace.GraphSpace.HigherOrderReflection
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_scalar_linear_map_coordinate_reconstruction
    {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    L=∑ l : Fin n,L (EuclideanSpace.single l 1) • EuclideanSpace.proj l := by
  ext v
  have hv : v=∑ l : Fin n,v l • EuclideanSpace.single l 1 := by
    ext l
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,EuclideanSpace.coe_proj]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem exists_actual_finite_order_closed_halfspace_scalar_extension
    {n : ℕ} (i : Fin n) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiffOn ℝ k f {x | 0≤x i}) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ k g ∧ EqOn g f {x | 0≤x i} := by
  classical
  induction k generalizing f with
  | zero =>
    have hS : IsClosed {x : EuclideanSpace ℝ (Fin n) | 0≤x i} :=
      isClosed_le continuous_const (EuclideanSpace.proj i).continuous
    let F : C({x : EuclideanSpace ℝ (Fin n) | 0≤x i},ℝ) :=
      ⟨fun x => f x,hf.continuousOn.restrict⟩
    obtain ⟨G,hG⟩ := F.exists_restrict_eq hS
    refine ⟨G,contDiff_zero.mpr G.continuous,?_⟩
    intro x hx
    exact congrArg (fun H : C({x : EuclideanSpace ℝ (Fin n) | 0≤x i},ℝ) =>
      H ⟨x,hx⟩) hG
  | succ k ih =>
    let S : Set (EuclideanSpace ℝ (Fin n)) := {x | 0≤x i}
    have hS : UniqueDiffOn ℝ S := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace i
    have hD : ContDiffOn ℝ k (fderivWithin ℝ f S) S :=
      hf.fderivWithin hS (by simp)
    have hPartial (l : Fin n) : ContDiffOn ℝ k
        (fun x => fderivWithin ℝ f S x (EuclideanSpace.single l 1)) S :=
      hD.clm_apply contDiffOn_const
    have hExtensions (l : Fin n) :=
      ih (fun x => fderivWithin ℝ f S x (EuclideanSpace.single l 1)) (hPartial l)
    choose q hq hqEq using hExtensions
    let D (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      ∑ l : Fin n,q l x • EuclideanSpace.proj l
    have hDC : ContDiff ℝ k D := by
      apply ContDiff.sum
      intro l _
      exact (hq l).smul_const _
    have hDEq (x : EuclideanSpace ℝ (Fin n)) (hx : x∈S) :
        D x=fderivWithin ℝ f S x := by
      dsimp only [D]
      simp_rw [fun l => hqEq l hx]
      exact (actual_scalar_linear_map_coordinate_reconstruction (fderivWithin ℝ f S x)).symm
    have hDer : ∀ x,0≤x i → HasFDerivWithinAt f (D x) S x := by
      intro x hx
      rw [hDEq x hx]
      exact (hf.differentiableOn (by simp) x hx).hasFDerivWithinAt
    refine ⟨weightedReflectionFun i (k+1) f,?_,?_⟩
    · exact contDiff_succ_weightedReflectionFun i k hDC hDer
    · intro x hx
      exact weightedReflectionFun_eq_of_nonneg i (k+1) f x hx

end WeightedCalderon.CriticalRegularity
