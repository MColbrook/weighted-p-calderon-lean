module

public import SingularSmoothPositivity
public import PhysicalOffDiagonalKernel
public import PhysicalCompactRepresentation
public import PositivePhysicalPatch

/-! A canonical actual positive global singular source kernel on an
arbitrary open regular set. The actual constrained H10 inverse, source
positivity, numerical bands, regular windows and physical kernel are
constructed. No inverse, cover, positivity or Green-law certificate is
an input. Critical points outside the regular set are allowed. The
remaining nonlinear background regularity and diagonal laws are not
asserted by this construction. Dimension two is retained.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
noncomputable section

namespace WeightedCalderon.SingularSource
open EllipticPdes MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open WeightedCalderon.SuperquadraticSource (regularOffDiagonal)
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (hp : 1 < p) (hp2 : p < 2)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγ : SmoothPositiveWeight D.carrier γ)
    (haCont : ContinuousOn a (closure (D.carrier : Set (Space (m+1)))))

include hγ haCont in
 theorem singular_regular_background_bounds
    (R : Set (Space (m+1))) (hRΩ : R ⊆ (D.carrier : Set (Space (m+1)))) :
    ∃ c C N : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < N ∧
      ContDiffOn ℝ (⊤ : ℕ∞) γ R ∧
      (∀ x ∈ R, c ≤ γ x) ∧ (∀ x ∈ R, γ x ≤ C) ∧ ∀ x ∈ R, ‖a x‖ ≤ N := by
  obtain ⟨c,hc,hγlo⟩ := hγ.lower_bound_on_closure D
  obtain ⟨C,hC,hγhi⟩ := hγ.bounded_on_closure D
  obtain ⟨N0,hN0⟩ := D.bounded.isCompact_closure.exists_bound_of_continuousOn haCont
  let N := |N0|+1
  have hN : 0 < N := by dsimp [N];positivity
  have hγR : ContDiffOn ℝ (⊤ : ℕ∞) γ R := by
    obtain ⟨O,hΩO,hγO⟩ := hγ.1
    exact hγO.mono (fun x hx => hΩO (subset_closure (hRΩ hx)))
  refine ⟨c,C,N,hc,hC,hN,hγR,fun x hx => hγlo x (subset_closure (hRΩ hx)),?_,?_⟩
  · intro x hx
    exact (le_abs_self (γ x)).trans (hγhi x (subset_closure (hRΩ hx)))
  · intro x hx
    exact (hN0 x (subset_closure (hRΩ hx))).trans ((le_abs_self N0).trans (by dsimp [N];linarith))

 def actualSingularSourceH1 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
    H¹((D.carrier : Set (Space (m+1)))) :=
  (h10SubtypeL (n := m+1) (Ω := (D.carrier : Set (Space (m+1))))).comp
    (actualSingularSource D hp hp2 γ a hγ haCont)

local notation "S0" => actualSingularSourceH1 D hp hp2 γ a hγ haCont

 theorem actualSingularSourceH1_nonnegative
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hF : ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ F x) :
    ∀ᵐ x ∂domainMeasure D.carrier, 0 ≤ wkpBaseCoordinateCLM (S0 F) x :=
  actualSingularSource_nonnegative D hp hp2 γ a hγ haCont F hF

 theorem actualSingularGreenCover
    (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)
    (q : Space (m+1) × Space (m+1)) (hq : q ∈ regularOffDiagonal R) :
    ∃ r : PhysicalKernelRectangle D.carrier p γ a S0 R, q.1 ∈ r.V ∧ q.2 ∈ r.U := by
  have hRΩ : R ⊆ (D.carrier : Set (Space (m+1))) := hRreg.trans inter_subset_left
  obtain ⟨c,C,N,hc,hC,hN,hγR,hlo,hhi,hahi⟩ :=
    singular_regular_background_bounds D γ a hγ haCont R hRΩ
  exact exists_physical_kernel_rectangle_at (m := m) D.carrier p γ a S0 R hR hRΩ c C N hp hc hC hN
    hγR haR hlo hhi (fun z hz => (hRreg hz).2) hahi
    (fun F ψ hr => (actualSingularSource_smoothTest D hp hp2 γ a hγ haCont F ψ hr).2.2)
    (actualSingularSource_value_symmetry D hp hp2 γ a hγ haCont) q.1 q.2 hq.1 hq.2.1 hq.2.2

variable (R : Set (Space (m+1))) (hR : IsOpen R)
    (hRreg : R ⊆ (D.carrier : Set (Space (m+1))) ∩ {y | a y ≠ 0})
    (haR : ContDiffOn ℝ (⊤ : ℕ∞) a R)
local notation "cover" => actualSingularGreenCover D hp hp2 γ a hγ haCont R hR hRreg haR

 def actualSingularGreenKernel : Space (m+1) × Space (m+1) → ℝ :=
  physicalPatchedKernel (m := m) D.carrier p γ a S0 R cover
local notation "Kern" => actualSingularGreenKernel D hp hp2 γ a hγ haCont R hR hRreg haR

 theorem actualSingularGreenKernel_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Kern (regularOffDiagonal R) :=
  physicalPatchedKernel_contDiffOn (m := m) D.carrier p γ a S0 R cover

 theorem actualSingularGreenKernel_symmetric (x y : Space (m+1)) : Kern (x,y) = Kern (y,x) :=
  physicalPatchedKernel_symmetric_all (m := m) D.carrier p γ a S0 R cover x y

 theorem actualSingularGreenKernel_diagonal (x : Space (m+1)) : Kern (x,x) = 0 :=
  physicalPatchedKernel_diagonal (m := m) D.carrier p γ a S0 R cover x

 theorem actualSingularGreenKernel_measurable : Measurable Kern :=
  physicalPatchedKernel_measurable (m := m) D.carrier p γ a S0 R cover hR

 theorem actualSingularGreenKernel_nonnegative (q : Space (m+1) × Space (m+1)) : 0 ≤ Kern q :=
  physical_patchedKernel_nonnegative_of_source_nonnegative (m := m) D.carrier p γ a S0
    (actualSingularSourceH1_nonnegative D hp hp2 γ a hγ haCont) R cover q

 theorem actualSingularGreenKernel_compact_source
    (K : Set (Space (m+1))) (hK : IsCompact K) (hKR : K ⊆ R)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (hF : ∀ᵐ y ∂domainMeasure D.carrier, y ∉ K → F y = 0)
    (x : Space (m+1)) (hx : x ∈ R) (hxK : x ∉ K) :
    ∃ (V : Set (Space (m+1))) (hV : IsOpen V) (hVΩ : V ⊆ (D.carrier : Set (Space (m+1)))),
      x ∈ V ∧ ∃ f : Space (m+1) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f V ∧
        f =ᵐ[SobolevSpace.domainMeasure (m+1) V]
          (wkpBaseCoordinateCLM (restrictCLM hV.measurableSet hVΩ (S0 F)) : Space (m+1) → ℝ) ∧
        Integrable (fun y => Kern (x,y) * F y) (domainMeasure D.carrier) ∧
          (∫ y, Kern (x,y) * F y ∂domainMeasure D.carrier) = f x := by
  have hRΩ : R ⊆ (D.carrier : Set (Space (m+1))) := hRreg.trans inter_subset_left
  obtain ⟨c,C,N,hc,hC,hN,hγR,hlo,hhi,hahi⟩ :=
    singular_regular_background_bounds D γ a hγ haCont R hRΩ
  exact physicalPatchedKernel_represents_compact_source (m := m) D.carrier p γ a S0 R cover hR hRΩ
    c C N hp hc hC hN hγR haR hlo hhi (fun z hz => (hRreg hz).2) hahi
    (fun F ψ hr => (actualSingularSource_smoothTest D hp hp2 γ a hγ haCont F ψ hr).2.2)
    (actualSingularSource_value_symmetry D hp hp2 γ a hγ haCont) K hK hKR F hF x hx hxK

end WeightedCalderon.SingularSource
end
