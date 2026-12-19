module

public import PDE.Elliptic.Regularity.Quasilinear.Boundary.LocalizedH2
public import ShiftedMonotoneFlux

/-! True halfspace H2 for the actual flux translated by smooth boundary data.
The real L2 flux coordinates are constructed from the unknown's actual L2
gradient. Strong monotonicity and the spatial growth bound are proved from
J and its actual Frechet derivative. The weak equation is the actual full
H10 equation; no H2 unknown, derivative-flux graph or boundary regularity
conclusion is assumed. Reuse: pinned PDEAtlas Team Apache-2.0 tangential
quotient/normal recovery theorem and Mathlib genuine Lp composition.
New assembly: Codex AI.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.Extension

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal InnerProductSpace Sobolev

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

 theorem shiftedIncrement_memLp {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace α] {μ : Measure α}
    (J : E → E) (K : ℝ≥0) (hK : LipschitzWith K J)
    {G g : α → E} (hG : MemLp G 2 μ) (hg : AEStronglyMeasurable g μ) :
    MemLp (fun x => J (G x+g x)-J (g x)) 2 μ := by
  apply (hG.norm.const_mul (K : ℝ)).mono'
    ((hK.continuous.comp_aestronglyMeasurable (hG.aestronglyMeasurable.add hg)).sub
      (hK.continuous.comp_aestronglyMeasurable hg))
  exact Eventually.of_forall fun x => by
    simpa only [Pi.sub_apply,Pi.add_apply,add_sub_cancel_right] using hK.norm_sub_le (G x+g x) (g x)

 def actualShiftedFluxCoordinate {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : ℝ≥0) (hK : LipschitzWith K J)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hg : Continuous g)
    (u : H10SpaceOn n Ω) (i : Fin n) : DerivLp n 2 Ω :=
  (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp_memLp'
    (shiftedIncrement_memLp J K hK (Lp.memLp (Lp.euclideanTuple (fun j => derivCoordCLM j u)))
      hg.aestronglyMeasurable)).toLp
        (fun x => (J (Lp.euclideanTuple (fun j => derivCoordCLM j u) x+g x)-J (g x)) i))

 theorem actualShiftedFluxCoordinate_ae {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : ℝ≥0) (hK : LipschitzWith K J)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hg : Continuous g)
    (u : H10SpaceOn n Ω) (i : Fin n) :
    (actualShiftedFluxCoordinate Ω J K hK g hg u i : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x =>
        (J (Lp.euclideanTuple (fun j => derivCoordCLM j u) x+g x)-J (g x)) i :=
  MemLp.coeFn_toLp _

 theorem exists_actual_shifted_halfspace_H2 {n : ℕ} [Fact (0 < n)]
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hJ : Differentiable ℝ J)
    (K L : ℝ≥0) (hK : LipschitzWith K J) (hL : LipschitzWith L (fderiv ℝ J))
    (m : ℝ) (hm : 0 < m)
    (hmono : ∀ z w,m*‖z-w‖^2≤⟪J z-J w,z-w⟫_ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Kg : ℝ≥0) (hg : LipschitzWith Kg g)
    (η : _root_.TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (D : ℝ≥0) (hη : LipschitzWith D η.toFun)
    (hηbound : ∀ x ∈ HalfSpace.upper n,|η.toFun x|≤1)
    (u : H10SpaceOn n (HalfSpace.upper n)) (f : DerivLp n 2 (HalfSpace.upper n))
    (heq : ∀ v : H10SpaceOn n (HalfSpace.upper n),
      (∑ i,⟪actualShiftedFluxCoordinate (HalfSpace.upper n) J K hK g hg.continuous u i,
        derivCoordCLM i v⟫_ℝ)=⟪f,baseCoordCLM v⟫_ℝ) :
    ∃ V : WkpSpaceOn n 2 2 (HalfSpace.upper n),
      V.val (baseIndex n 2)=baseCoordCLM (cutoffH10 (HalfSpace.isOpen_upper n) η u) ∧
      ‖V‖≤localizedH2EstimateConstant m (L*Kg) K D η*
        (‖f‖+‖u‖+∑ i,‖actualShiftedFluxCoordinate (HalfSpace.upper n) J K hK g hg.continuous u i‖) := by
  let A (x z : EuclideanSpace ℝ (Fin n)) := J (z+g x)-J (g x)
  let q := actualShiftedFluxCoordinate (HalfSpace.upper n) J K hK g hg.continuous u
  have hM (x : EuclideanSpace ℝ (Fin n)) (z w : EuclideanSpace ℝ (Fin n)) :
      m*‖z-w‖*‖z-w‖≤⟪A x z-A x w,z-w⟫_ℝ := by
    have h := shiftedWeightedFlux_strong_monotone J (fun _ => 1) g m 1 hm.le (by norm_num)
      hmono (fun _ => le_rfl) x z w
    simpa only [shiftedWeightedFlux,one_smul,one_mul,pow_two,mul_assoc,A] using h
  have hVariation (x y z w : EuclideanSpace ℝ (Fin n)) :
      ‖A y w-A x z‖≤((L*Kg : ℝ≥0) : ℝ)*‖y-x‖*‖z‖+(K : ℝ)*‖w-z‖ := by
    have h := shiftedWeightedFlux_variation_bound J hJ K L hK hL (fun _ => 1) g 1 0 Kg
      (fun _ => by norm_num) (by intro x y; simp) hg x y z w
    simpa only [shiftedWeightedFlux,one_smul,zero_mul,zero_add,one_mul,A] using h
  have hrep : ∀ᵐ x ∂domainMeasure n (HalfSpace.upper n),
      A x (Lp.euclideanTuple (fun i => derivCoordCLM i u) x)=Lp.euclideanTuple q x := by
    have hq := ae_all_iff.mpr fun i => actualShiftedFluxCoordinate_ae
      (HalfSpace.upper n) J K hK g hg.continuous u i
    filter_upwards [Lp.euclideanTuple_apply_ae q,hq] with x hx hqx
    apply PiLp.ext
    intro i
    rw [hx i,hqx i]
  exact exists_localized_H2_of_monotone_weakEquation A (L*Kg) K hm
    (fun x _ => hM x) (fun x _ y _ => hVariation x y) η hη hηbound u q f hrep
      (ρ := 1) (by norm_num) (fun k hk h _ _ => heq (localizedTangentialTest η k hk h u))
        (fun φ => heq (cutoffH10 (HalfSpace.isOpen_upper n) η (testFunctionToH10 φ)))


end WeightedCalderon.Extension
