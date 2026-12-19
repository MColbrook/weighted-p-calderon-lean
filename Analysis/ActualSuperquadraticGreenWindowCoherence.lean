module
public import ActualSuperquadraticGreenWindowAccessors
public import ActualSuperquadraticInterfaceReadoutCoherence
public import PhysicalEnlargedH10SourceCoherence
/-! Exact accessors of the CONSTRUCTED compact source window.
All parameters are explicitly bound, preserving the literal actual M/L/G source.
Codex AI; attributed genuine coupled source and
native Green construction reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior.SuperquadraticCompactGreenWindow
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SuperquadraticSource
open WeightedCalderon.PhysicalExterior WeightedCalderon.GreenSource
open MeasureTheory Set TopologicalSpace
open scoped ENNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem room_inside
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
    {D Dhat : SmoothBoundedDomain (m+1)} {O : Opens (Space (m+1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    {hp : 2<p} {γ : Space (m+1)→ℝ} {a : Space (m+1)→Space (m+1)}
    {hγ : SmoothPositiveWeight D.carrier γ}
    {ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))}
    {bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1)))}
    {hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE)}
    {hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1)))}
    {T : Set (Space (m+1))} {g : CalderonN.MetricField (m+1)} {K : Set (Space (m+1))}
    (w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K) :
    (w.room : Set (Space (m+1)))⊆T :=
  w.nativeWindow.room_inside.trans w.sourceInside

theorem kernel_smooth
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
    {D Dhat : SmoothBoundedDomain (m+1)} {O : Opens (Space (m+1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    {hp : 2<p} {γ : Space (m+1)→ℝ} {a : Space (m+1)→Space (m+1)}
    {hγ : SmoothPositiveWeight D.carrier γ}
    {ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))}
    {bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1)))}
    {hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE)}
    {hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1)))}
    {T : Set (Space (m+1))} {g : CalderonN.MetricField (m+1)} {K : Set (Space (m+1))}
    (w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K) :
    ContDiffOn ℝ ∞ w.kernel (CalderonN.OffDiagonal (w.room : Set (Space (m+1)))) :=
  w.green.1

theorem kernel_symmetric
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
    {D Dhat : SmoothBoundedDomain (m+1)} {O : Opens (Space (m+1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    {hp : 2<p} {γ : Space (m+1)→ℝ} {a : Space (m+1)→Space (m+1)}
    {hγ : SmoothPositiveWeight D.carrier γ}
    {ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))}
    {bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1)))}
    {hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE)}
    {hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1)))}
    {T : Set (Space (m+1))} {g : CalderonN.MetricField (m+1)} {K : Set (Space (m+1))}
    (w : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K) :
    ∀ q∈CalderonN.OffDiagonal (w.room : Set (Space (m+1))),w.kernel q=w.kernel (q.2,q.1) :=
  w.green.2.1


theorem graph_agree_on_overlap
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
    {D Dhat : SmoothBoundedDomain (m+1)} {O : Opens (Space (m+1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    {hp : 2<p} {γ : Space (m+1)→ℝ} {a : Space (m+1)→Space (m+1)}
    {hγ : SmoothPositiveWeight D.carrier γ}
    {ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))}
    {bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1)))}
    {hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE)}
    {hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1)))}
    {T : Set (Space (m+1))} {g : CalderonN.MetricField (m+1)} {K1 K2 : Set (Space (m+1))}
    (hExterior : (O : Set (Space (m+1)))=(Dhat.carrier : Set (Space (m+1)))\closure (D.carrier : Set (Space (m+1))))
    (w1 : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K1)
    (w2 : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K2) :
    ∀ u z,
      restrictCLM (w1.room.isOpen.inter w2.room.isOpen).measurableSet
        (subset_univ ((w1.room : Set (Space (m+1)))∩(w2.room : Set (Space (m+1))))) (w1.gluing (u,z))=
      restrictCLM (w1.room.isOpen.inter w2.room.isOpen).measurableSet
        (subset_univ ((w1.room : Set (Space (m+1)))∩(w2.room : Set (Space (m+1))))) (w2.gluing (u,z)) := by
  have hCl : closure (w1.room : Set (Space (m+1)))⊆closure (w1.sourceRoom : Set (Space (m+1))) :=
    closure_mono w1.nativeWindow.room_inside
  have hCompact : IsCompact (closure (w1.room : Set (Space (m+1)))) :=
    w1.compactSource.of_isClosed_subset isClosed_closure hCl
  have hInside : (w1.room : Set (Space (m+1)))∩(w2.room : Set (Space (m+1)))⊆Dhat.carrier :=
    fun x hx => w1.nativeWindow.inside hx.1
  exact actual_superquadratic_glued_interface_graph_coherence
    D hp γ a hγ ha Dhat O w1.room w2.room hExterior hCompact
    (hCl.trans w1.accessibleSource) hInside
    (frontier (Dhat.carrier : Set (Space (m+1)))) w1.gluing w2.gluing w1.exterior w2.exterior
    (fun Q hQD hQW J hj u z =>
      w1.reading Q hQD (hQW.trans w1.nativeWindow.room_inside) J hj u z)
    (fun Q hQD hQW J hj u z =>
      w2.reading Q hQD (hQW.trans w2.nativeWindow.room_inside) J hj u z)

theorem kernel_agree_on_overlap
    {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] [Fact (0 < m+1)]
    {D Dhat : SmoothBoundedDomain (m+1)} {O : Opens (Space (m+1))}
    [SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (O : Set (Space (m+1)))]
    {hp : 2<p} {γ : Space (m+1)→ℝ} {a : Space (m+1)→Space (m+1)}
    {hγ : SmoothPositiveWeight D.carrier γ}
    {ha : ContinuousOn a (closure (D.carrier : Set (Space (m+1))))}
    {bE : Fin (m+1)→Fin (m+1)→DerivLp (m+1) ∞ (O : Set (Space (m+1)))}
    {hB : IsCoercive (exteriorMatrixForm O (frontier (Dhat.carrier : Set (Space (m+1)))) bE)}
    {hΓO : frontier (Dhat.carrier : Set (Space (m+1)))⊆frontier (O : Set (Space (m+1)))}
    {T : Set (Space (m+1))} {g : CalderonN.MetricField (m+1)} {K1 K2 : Set (Space (m+1))}
    (hExterior : (O : Set (Space (m+1)))=(Dhat.carrier : Set (Space (m+1)))\closure (D.carrier : Set (Space (m+1))))
    (w1 : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K1)
    (w2 : SuperquadraticCompactGreenWindow D Dhat O hp γ a hγ ha bE hB hΓO T g K2) :
    EqOn w1.kernel w2.kernel
      (CalderonN.OffDiagonal ((w1.room : Set (Space (m+1)))∩(w2.room : Set (Space (m+1))))) := by
  let W : Opens (Space (m+1)) := w1.room⊓w2.room
  have hWD : (W : Set (Space (m+1)))⊆Dhat.carrier := fun x hx => w1.nativeWindow.inside hx.1
  have hGraph := graph_agree_on_overlap hExterior w1 w2
  have hQ : ∀ F : DerivLp (m+1) 2 (W : Set (Space (m+1))),
      restrictCLM W.isOpen.measurableSet hWD
        (w1.source (sourceExtension (Dhat.carrier : Set (Space (m+1))) (W : Set (Space (m+1)))
          W.isOpen.measurableSet F)).val =
      restrictCLM W.isOpen.measurableSet hWD
        (w2.source (sourceExtension (Dhat.carrier : Set (Space (m+1))) (W : Set (Space (m+1)))
          W.isOpen.measurableSet F)).val := by
    intro F
    exact exteriorEnlargedH10Source_eq_on_supported_graph_room
      Dhat O W hΓO hWD bE hB
      (actualSuperquadraticInteriorSpace D hp γ a hγ ha).toSubmodule
      (actualSuperquadraticExteriorInteriorLift D hp γ a hγ ha O
        (frontier (Dhat.carrier : Set (Space (m+1)))))
      w1.gluing w2.gluing w1.exterior w2.exterior
      (fun t => by rcases t with ⟨u,z⟩; exact hGraph u z) F
  exact ActualMatchedKernelWindow.agree_exterior D Dhat
    (CalderonN.divergenceCoeff w1.model) (CalderonN.divergenceCoeff w2.model)
    (smoothMetric_divergenceCoeff_global w1.model w1.smoothModel)
    (smoothMetric_divergenceCoeff_global w2.model w2.smoothModel)
    w1.nativeElliptic w2.nativeElliptic w1.source w2.source
    (w1.sourceRoom : Set (Space (m+1))) (w2.sourceRoom : Set (Space (m+1)))
    w1.nativeWindow w2.nativeWindow W W hWD inf_le_left inf_le_right
    (le_refl _) hQ

end WeightedCalderon.PhysicalExterior.SuperquadraticCompactGreenWindow
