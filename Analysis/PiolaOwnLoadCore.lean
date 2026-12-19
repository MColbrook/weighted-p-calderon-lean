module

public import NativeFluxOwnLoad
public import PDE.Elliptic.Regularity.Boundary.Flux.CutoffIdentity
public import PDE.Elliptic.Regularity.Boundary.Flux.LoadExtension

/-! True original Piola equation identifies the extended nonlinear load.
Only the ORIGINAL physical zero-source native equation and literal AE
Piola agreement of actual H1 target flux rows are used. The pinned real
weak change of variables proves the actual cutoff-tested target equation.
The zero physical scalar load is transported by its TRUE L2 extension,
whose norm forces it to be the zero class; no inverse-point evaluation
of an exceptional zero representative is made. Actual H10/L2 density
then shows the constructed negative-divergence load vanishes on the
ENTIRE equality-one core. No extended global original PDE or supplied
normal law is inferred outside that core. Reuse attributed actual Piola,
L2 extension and native locality proofs. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Boundary
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

theorem actual_H1_Piola_flux_own_load_zero_on_core {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (A : SobolevSpace.Boundary.C1ExtensionAtlas n Ω) (a : Fin A.N)
    (q : Fin n → DerivLp n 2 Ω)
    (hweak : ∀ v : H10SpaceOn n Ω,
      (∑ i,⟪q i,derivCoordCLM i v⟫_ℝ)=⟪(0 : DerivLp n 2 Ω),baseCoordCLM v⟫_ℝ)
    (χ : _root_.TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hχ : tsupport χ.toFun ⊆ (A.chart a).target)
    (Q : Fin n → WkpSpaceOn n 1 2 (HalfSpace.upper n))
    (hQ : ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),y ∈ tsupport χ.toFun →∀ i,
      wkpBaseCoordinateCLM (Q i) y=
        (piolaTransform (A.chart a) (fun x => WithLp.toLp 2 (fun j => q j x)) y) i) :
    ∀ᵐ y ∂domainMeasure n (HalfSpace.upper n),χ y=1 → nativeFluxOwnLoad Q y=0 := by
  obtain ⟨C,hC,hload⟩ := exists_chartLoad_extension A a
  obtain ⟨F,hFnorm,hF⟩ := hload (0 : DerivLp n 2 Ω)
  have hFzero : F=0 := norm_eq_zero.mp (le_antisymm (by simpa only [norm_zero,mul_zero] using hFnorm)
    (norm_nonneg F))
  have htarget (v : H10SpaceOn n (HalfSpace.upper n)) :
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫_ℝ)=
        ⟪(0 : DerivLp n 2 (HalfSpace.upper n)),baseCoordCLM (cutoffH10 (HalfSpace.isOpen_upper n) χ v)⟫_ℝ := by
    have h := weakFlux_chartPullback_cutoff_identity A a q (0 : DerivLp n 2 Ω) hweak χ hχ
      (fun i => wkpBaseCoordinateCLM (Q i)) F hQ
      (hF.mono (fun y hy hyχ => hy (hχ hyχ))) v
    simpa only [hFzero] using h
  have heq := native_flux_own_load_eq_on_original_cutoff (HalfSpace.isOpen_upper n) Q
    (0 : DerivLp n 2 (HalfSpace.upper n)) χ htarget
  filter_upwards [heq,Lp.coeFn_zero ℝ 2 (domainMeasure n (HalfSpace.upper n))] with y hy hz hχy
  exact (hy hχy).trans hz

end WeightedCalderon.CriticalRegularity
