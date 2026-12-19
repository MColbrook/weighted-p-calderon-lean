module

public import NativeMetricGreenPotential
public import NativeOffDiagonalProjectionReading

/-! Direct source potentials for distribution-defined metric Green kernels.
The true product Green law constructs a globally smooth Poisson reading; genuine
native off-diagonal representation and separated-support Fubini identify it with
the LITERAL weighted kernel integral outside the actual source support. No L1
pole column, reference Green, inverse or smooth-potential certificate is input.
Codex AI; actual native LF projection, root metric
test calculus/local Poisson solve and attributed off-diagonal integration reused. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace WeightedCalderon.DistributionRegularity
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Distributions
open CalderonN
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem metric_kernel_density_contDiffOn
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E))) :
    ContDiffOn ℝ ∞ (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
      (OffDiagonal (S : Set E)) := by
  have hρ := contDiffOn_metric_volume hg
  exact ((hρ.comp contDiffOn_fst (fun _ hz => hz.1)).mul hG).mul
    (hρ.comp contDiffOn_snd (fun _ hz => hz.2.1))

theorem weighted_kernel_integral_factor (ρ : E → ℝ) (G : E × E → ℝ)
    (f : E → ℝ) (x : E) :
    (∫ y, (ρ x*G (x,y)*ρ y)*f y) =
      ρ x*(∫ y, G (x,y)*f y*ρ y) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by ring)

theorem native_metric_kernel_source_integral_off_support
    (S : Opens E) (g : MetricField n) (hg : SmoothMetric (S : Set E) g)
    (T : 𝓓'(nativeProductDomain S S,ℝ))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hToff : T.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (f : 𝓓(S,ℝ)) (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u (S : Set E))
    (hread : ∀ q ∈ (S : Set E), ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
      (nativeTensorProjection S S T f).comp
          (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
        Distribution.ofFun O (fun x => chartVolume g x*u x)
          (volume.restrict (O : Set E)) ⊤) :
    EqOn u (fun x => ∫ y, G (x,y)*f y*chartVolume g y)
      ((S : Set E) \ tsupport (f : E → ℝ)) := by
  let Q : Opens E := ⟨(S : Set E) \ tsupport (f : E → ℝ),
    S.isOpen.sdiff (isClosed_tsupport f)⟩
  have hQS : Q ≤ S := fun _ hx => hx.1
  have hsep : Disjoint (Q : Set E) (tsupport (f : E → ℝ)) := by
    apply Set.disjoint_left.mpr
    intro x hx hf
    exact hx.2 hf
  let H : E × E → ℝ := fun z => chartVolume g z.1*G z*chartVolume g z.2
  have hH : ContDiffOn ℝ ∞ H (OffDiagonal (S : Set E)) :=
    metric_kernel_density_contDiffOn S g hg G hG
  let I : E → ℝ := fun x => ∫ y, H (x,y)*f y
  have hI : ContDiffOn ℝ ∞ I (Q : Set E) :=
    separated_native_source_integral_smooth S Q hQS H hH f hsep
  have hTI : (nativeTensorProjection S S T f).comp
        (TestFunction.monoCLM ℝ : 𝓓(Q,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
      Distribution.ofFun Q I (volume.restrict (Q : Set E)) ⊤ :=
    nativeTensorProjection_offDiagonal_reading S Q hQS T H hH hToff f hsep
  intro x hx
  obtain ⟨O,hxO,hOS,hTu⟩ := hread x hx.1
  have hρu : ContDiffOn ℝ ∞ (fun y => chartVolume g y*u y) (O : Set E) :=
    ((contDiffOn_metric_volume hg).mono hOS).mul (hu.mono hOS)
  have he := native_distribution_density_readings_agree S O Q hOS hQS
    (fun _ => (1 : ℝ)) contDiffOn_const (fun _ _ => one_ne_zero)
    (nativeTensorProjection S S T f) (fun y => chartVolume g y*u y) I hρu hI
    (by simpa only [one_mul] using hTu) (by simpa only [one_mul] using hTI)
  have hxQ : x ∈ (Q : Set E) := hx
  have hfactor := weighted_kernel_integral_factor (chartVolume g) G f x
  have heq : chartVolume g x*u x =
      chartVolume g x*(∫ y, G (x,y)*f y*chartVolume g y) :=
    (he ⟨hxO,hxQ⟩).trans hfactor
  exact mul_left_cancel₀ (metricDensity_nonzero S g hg x hx.1) heq

theorem native_metric_green_exists_smooth_integral_potential
    (hn : 0 < n) (S : Opens E) (g : MetricField n)
    (hg : SmoothMetric (S : Set E) g)
    (K : 𝓓'(nativeProductDomain S S,ℝ))
    (hK : ∀ Ψ : 𝓓(nativeProductDomain S S,ℝ),
      K (nativeFirstVariableMetricNegativeTestCLM hn S S g hg Ψ) =
        ∫ x, Ψ (x,x)*chartVolume g x ∂volume.restrict (S : Set E))
    (G : E × E → ℝ) (hG : ContDiffOn ℝ ∞ G (OffDiagonal (S : Set E)))
    (hKoff : K.comp (TestFunction.monoCLM ℝ :
        𝓓(nativeOffDiagonalDomain S,ℝ) →L[ℝ] 𝓓(nativeProductDomain S S,ℝ)) =
      Distribution.ofFun (nativeOffDiagonalDomain S)
        (fun z : E × E => chartVolume g z.1*G z*chartVolume g z.2)
        (volume.restrict (nativeOffDiagonalDomain S : Set (E × E))) ⊤)
    (f : 𝓓(S,ℝ)) :
    ∃ u : E → ℝ, ContDiffOn ℝ ∞ u (S : Set E) ∧
      (∀ x ∈ (S : Set E), -laplace g u x = f x) ∧
      EqOn u (fun x => ∫ y, G (x,y)*f y*chartVolume g y)
        ((S : Set E) \ tsupport (f : E → ℝ)) ∧
      ∀ q ∈ (S : Set E), ∃ (O : Opens E), q ∈ (O : Set E) ∧ O ≤ S ∧
        (nativeTensorProjection S S K f).comp
            (TestFunction.monoCLM ℝ : 𝓓(O,ℝ) →L[ℝ] 𝓓(S,ℝ)) =
          Distribution.ofFun O (fun x => chartVolume g x*u x)
            (volume.restrict (O : Set E)) ⊤ := by
  obtain ⟨u,hu,hP,hread⟩ :=
    native_metric_green_exists_smooth_source_potential hn S g hg K hK f
  exact ⟨u,hu,hP,native_metric_kernel_source_integral_off_support
    S g hg K G hG hKoff f u hu hread,hread⟩

end WeightedCalderon.DistributionRegularity
end
