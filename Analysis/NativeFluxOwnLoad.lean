module

public import NativeH1DivergenceIdentity
public import PDE.Analysis.MeasureTheory.Lp.MultiplierPairing
public import PDE.Spaces.Sobolev.Localization.Cutoff.Coordinates

/-! True global L2 load of an actual native H1 flux and its LOCAL source.
The negative sum of genuine first weak rows constructs an actual scalar
L2 load and proves its all-H10 weak equation. A true cutoff-tested
original source equation identifies that constructed load on the entire
equality-one core, using actual H10/L2 density and genuine multiplier
representatives. The constructed load may differ outside the core;
no global extended source PDE is asserted. This is the precise locality
bridge for compactly extended nonlinear chart fluxes.
Reuse attributed native H1/H10 integration by parts, true dense base
coordinate and actual cutoff multiplier rows. Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

def nativeFluxOwnLoad {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) : DerivLp n 2 Ω :=
  -(∑ i,wkpCoordinateCLM (singleDerivIndex n i) (Q i))

theorem native_flux_own_load_weak_equation {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) (v : H10SpaceOn n Ω) :
    (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i v⟫_ℝ)=
      ⟪nativeFluxOwnLoad Q,baseCoordCLM v⟫_ℝ := by
  simp_rw [native_H1_firstDerivative_H10_pairing]
  simp only [nativeFluxOwnLoad,inner_neg_left,sum_inner,Finset.sum_neg_distrib]

theorem native_L2_eq_on_cutoff_of_H10_pairings {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (f g : DerivLp n 2 Ω)
    (χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hpair : ∀ v : H10SpaceOn n Ω,
      ⟪f,baseCoordCLM (cutoffH10 hΩ χ v)⟫_ℝ=
        ⟪g,baseCoordCLM (cutoffH10 hΩ χ v)⟫_ℝ) :
    ∀ᵐ x ∂domainMeasure n Ω,χ x=1 → f x=g x := by
  let q : DerivLp n ∞ Ω := testFunctionLpTop χ
  let z : DerivLp n 2 Ω := q • (f-g)
  have hztest (v : H10SpaceOn n Ω) : ⟪z,baseCoordCLM v⟫_ℝ=0 := by
    have h := hpair v
    rw [baseCoordCLM_cutoffH10] at h
    change ⟪q • (f-g),baseCoordCLM v⟫_ℝ=0
    rw [Lp.inner_lpSMul_left,inner_sub_left]
    exact sub_eq_zero.mpr h
  have hzfun : (fun y : DerivLp n 2 Ω => ⟪z,y⟫_ℝ)=(fun _ => 0) := by
    apply (baseCoordCLM_denseRange hΩ).equalizer (innerSL ℝ z).continuous continuous_const
    funext v
    exact hztest v
  have hz : z=0 := inner_self_eq_zero.mp (congrFun hzfun z)
  have hzero : (z : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω] fun _ => 0 := by
    rw [hz]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [hzero,Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) q (f-g),
    testFunctionLpTop_apply_ae (Ω := Ω) χ,Lp.coeFn_sub f g] with x hz hm hχ hs hx
  change z x=0 at hz
  change (q • (f-g)) x=q x*(f-g) x at hm
  change q x=χ x at hχ
  change (f-g) x=f x-g x at hs
  have hdiff : f x-g x=0 := by
    calc
      _ = q x*(f-g) x := by rw [hχ,hx,one_mul,hs]
      _ = 0 := hm.symm.trans hz
  exact sub_eq_zero.mp hdiff

theorem native_flux_own_load_eq_on_original_cutoff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (Q : Fin n → WkpSpaceOn n 1 2 Ω) (f : DerivLp n 2 Ω)
    (χ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin n))) ℝ ⊤)
    (hweak : ∀ v : H10SpaceOn n Ω,
      (∑ i,⟪wkpBaseCoordinateCLM (Q i),derivCoordCLM i (cutoffH10 hΩ χ v)⟫_ℝ)=
        ⟪f,baseCoordCLM (cutoffH10 hΩ χ v)⟫_ℝ) :
    ∀ᵐ x ∂domainMeasure n Ω,χ x=1 → nativeFluxOwnLoad Q x=f x := by
  apply native_L2_eq_on_cutoff_of_H10_pairings hΩ (nativeFluxOwnLoad Q) f χ
  intro v
  exact (native_flux_own_load_weak_equation Q (cutoffH10 hΩ χ v)).symm.trans (hweak v)

end WeightedCalderon.CriticalRegularity
