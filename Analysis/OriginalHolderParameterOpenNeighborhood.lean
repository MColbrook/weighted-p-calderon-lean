module
public import OriginalHolderGradientMinimum
public import OriginalHolderClosedGradient
public import FullHolderNonlinearOpenDomain
public import FullHolderActualGradientPerturbationBound
public import FullHolderPositiveNeighborhood
/-! Actual positive/noncritical OPEN room for the original nonlinear
C1 map. Its radii and positive floors are constructed from original
compact minima, before every parameter and unknown state. The literal
gradient floor is m0/2 with m0 the attained original minimum. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set
open WeightedCalderon.WeakProblem
open scoped Topology ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem exists_original_holder_open_positive_noncritical_domain
    (D : SmoothBoundedDomain (m+1)) (a p : ℝ)
    (gamma fBoundary u : E → ℝ) (g : E → E)
    (hgamma : SmoothPositiveWeight D.carrier gamma)
    (B : OriginalHolderNonlinearBackground D a p gamma fBoundary u g) :
    ∃ (O : Set (OriginalHolder1 D a×OriginalHolderZero D a)) (e m0 delta : ℝ),
      0 < e ∧ 0 < m0 ∧ 0 < delta ∧
      delta=m0/(2*(((m+1 : ℕ) : ℝ)+1)) ∧
      (∃ x0 : E,x0∈closure (D.carrier : Set E) ∧ ‖gradient B.psi x0‖=m0 ∧
        ∀ x∈closure (D.carrier : Set E),m0≤‖gradient B.psi x‖) ∧
      IsOpen O ∧ (B.coefficient,0)∈O ∧
      ContDiffOn ℝ 1
        (originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1) O ∧
      ∀ z∈O,
        (∀ x : closure (D.carrier : Set E),
          e≤holderScalarValue _ z.1.val.1 x) ∧
        ‖z.2‖<delta ∧
        ‖holderNormalizedSquaredLength (closure (D.carrier : Set E)) (m+1) a
          B.scalar.val.2.1 B.reciprocal
          (holderFull2Shift (closure (D.carrier : Set E)) (m+1)
            (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
            {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar z.2).val.2.1‖ < 1 ∧
        ∀ x : closure (D.carrier : Set E),
          m0/2≤‖originalHolderClosedGradient D a
            (holderFull2Shift (closure (D.carrier : Set E)) (m+1)
              (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
              {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar z.2) x‖ := by
  have hPositive : ∃ e : ℝ,0 < e ∧ ∀ coefficient : OriginalHolder1 D a,
      ‖coefficient-B.coefficient‖<e →
      ∀ x : closure (D.carrier : Set E),e≤holderScalarValue _ coefficient.val.1 x := by
    letI : CompactSpace (closure (D.carrier : Set E)) :=
      isCompact_iff_compactSpace.mp D.bounded.isCompact_closure
    exact fullHolder1_exists_uniform_positive_norm_neighborhood
      (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D)
      (D.carrier : Set E) D.carrier.isOpen a B.coefficient
      (fun x => (B.coefficient_value x).symm ▸ hgamma.2 x x.property)
  let e := Classical.choose hPositive
  have hE := Classical.choose_spec hPositive
  have hMinimum := originalHolderBackground_exists_actual_gradient_minimum
    D a p gamma fBoundary u g B
  let m0 := Classical.choose hMinimum
  have hMin := Classical.choose_spec hMinimum
  have hFloor : ∀ x : closure (D.carrier : Set E),m0≤‖gradient B.psi x‖ :=
    fun x => (Classical.choose_spec hMin.2).2.2 x x.property
  let delta : ℝ := m0/(2*(((m+1 : ℕ) : ℝ)+1))
  have hDelta : 0 < delta := div_pos hMin.1 (by positivity)
  let O : Set (OriginalHolder1 D a×OriginalHolderZero D a) :=
    holderDirichletRegularDomain (closure (D.carrier : Set E)) (m+1)
      (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
      {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar B.reciprocal ∩
      {z | ‖z.1-B.coefficient‖<e ∧ ‖z.2‖<delta}
  have hO : IsOpen O :=
    (holderDirichletRegularDomain_isOpen (closure (D.carrier : Set E)) (m+1)
      (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
      {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar B.reciprocal).inter
      ((isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const))
  have hBase : (B.coefficient,0)∈O := by
    refine ⟨holderDirichletRegularDomain_background
      (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D)
      (D.carrier : Set E) D.carrier.isOpen a
      {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar B.reciprocal B.coefficient,?_,?_⟩
    · simpa only [sub_self,norm_zero] using hE.1
    · simpa only [norm_zero] using hDelta
  have hC1 : ContDiffOn ℝ 1
      (originalHolderNonlinearMap D a p B.scalar B.reciprocal B.power0 B.power1) O := by
    exact (holderNonlinearDirichletMap_contDiffOn_regularDomain
      (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D)
      (D.carrier : Set E) D.carrier.isOpen a
      {x | (x : E)∈frontier (D.carrier : Set E)}
      p B.scalar B.reciprocal B.power0 B.power1).mono (fun z hz => hz.1)
  refine ⟨O,e,m0,delta,hE.1,hMin.1,hDelta,rfl,hMin.2,hO,hBase,hC1,?_⟩
  intro z hz
  refine ⟨hE.2 z.1 hz.2.1,hz.2.2,?_,?_⟩
  · exact hz.1
  · exact fullHolder_actual_gradient_half_floor
      (closure (D.carrier : Set E)) (m+1) (originalHolderClosureRetraction D)
      (D.carrier : Set E) D.carrier.isOpen a
      {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar z.2
      (fun x => gradient B.psi x)
      (originalHolderClosedGradient D a
        (holderFull2Shift (closure (D.carrier : Set E)) (m+1)
          (originalHolderClosureRetraction D) (D.carrier : Set E) D.carrier.isOpen a
          {x | (x : E)∈frontier (D.carrier : Set E)} B.scalar z.2))
      (fun i x => (B.scalar_gradient i x).symm)
      (fun i x => rfl) m0 hMin.1 hFloor hz.2.2

end WeightedCalderon.HolderBanach
end
