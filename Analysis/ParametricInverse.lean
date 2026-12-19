module

public import CorrectedSlowCoordinates
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Actual smooth parameter dependence of fiberwise inverses

The proof uses the genuine full product-space inverse function theorem.
Attribution: Heather Macbeth and Sebastien Gouezel, Mathlib's
InverseFunctionTheorem.ContDiff and ContDiff.Operations, Apache-2.0.
-/

@[expose] public section

namespace WeightedCalderon.Profile

open Set Filter
open scoped ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def triangularLinearEquiv (e : E ≃L[ℝ] E) (b : E) : (E × ℝ) ≃ₗ[ℝ] (E × ℝ) where
  toFun z := (e z.1 + z.2 • b, z.2)
  invFun z := (e.symm (z.1 - z.2 • b), z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' z w := by ext <;> simp [map_add, add_smul] <;> module
  map_smul' c z := by ext <;> simp [map_smul, smul_add, smul_smul, mul_comm]

def triangularEquiv (e : E ≃L[ℝ] E) (b : E) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  (triangularLinearEquiv e b).toContinuousLinearEquiv

theorem hasFDerivAt_fiberMap (f : E × ℝ → E) (hf : ContDiff ℝ ∞ f)
    (x : E) (h : ℝ) (e : E ≃L[ℝ] E) (he : HasFDerivAt (fun y => f (y, h)) (e : E →L[ℝ] E) x) :
    HasFDerivAt (fun z : E × ℝ => (f z, z.2))
      (triangularEquiv e (fderiv ℝ f (x, h) (0, 1)) : (E × ℝ) →L[ℝ] (E × ℝ)) (x, h) := by
  have hpart : Parametric.partialFirst f (x, h) = (e : E →L[ℝ] E) :=
    (Parametric.partialFirst_hasFDerivAt f hf x h).unique he
  have hsplit (v : E) (t : ℝ) :
      fderiv ℝ f (x, h) (v, t) = e v + t • fderiv ℝ f (x, h) (0, 1) := by
    have hdir : (v, t) = (v, (0 : ℝ)) + t • ((0 : E), 1) := by ext <;> simp
    rw [hdir, map_add, map_smul]
    congr 1
    change Parametric.partialFirst f (x, h) v = e v
    rw [hpart]
    rfl
  have hd := ((hf.differentiable (by simp) (x, h)).hasFDerivAt).prodMk
    ((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt (x := (x, h)))
  convert! hd using 1
  apply ContinuousLinearMap.ext
  intro z
  change (e z.1 + z.2 • fderiv ℝ f (x, h) (0, 1), z.2) =
    (fderiv ℝ f (x, h) z, z.2)
  rw [← hsplit]

/-- Joint smoothness is proved using a full-dimensional local inverse
and actual local uniqueness in each parameter fiber. -/
theorem contDiffAt_parameter_inverse (f g : E × ℝ → E) (hf : ContDiff ℝ ∞ f)
    (ρ : ℝ) (hinj : ∀ h : ℝ, |h| < ρ → Function.Injective (fun x => f (x, h)))
    (hri : ∀ y : E, ∀ h : ℝ, |h| < ρ → f (g (y, h), h) = y)
    (y : E) (h : ℝ) (hh : |h| < ρ) (e : E ≃L[ℝ] E)
    (he : HasFDerivAt (fun x => f (x, h)) (e : E →L[ℝ] E) (g (y, h))) :
    ContDiffAt ℝ ∞ g (y, h) := by
  let F : E × ℝ → E × ℝ := fun z => (f z, z.2)
  let x : E := g (y, h)
  have hF : ContDiff ℝ ∞ F := hf.prodMk contDiff_snd
  let d := triangularEquiv e (fderiv ℝ f (x, h) (0, 1))
  have hD : HasFDerivAt F (d : E × ℝ →L[ℝ] E × ℝ) (x, h) := hasFDerivAt_fiberMap f hf x h e he
  have hFa : ContDiffAt ℝ ∞ F (x, h) := hF.contDiffAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let L := hFa.toOpenPartialHomeomorph F hD hn
  have hX : (x, h) ∈ L.source := hFa.mem_toOpenPartialHomeomorph_source hD hn
  have hright : F (x, h) = (y, h) := by
    change (f (g (y, h), h), h) = (y, h)
    rw [hri y h hh]
  have hY : (y, h) ∈ L.target := by
    rw [← hright]
    exact hFa.image_mem_toOpenPartialHomeomorph_target hD hn
  have hLi : L.symm (y, h) = (x, h) := by
    rw [← hright]
    exact L.left_inv hX
  have hLs : ContDiffAt ℝ ∞ L.symm (y, h) := by
    apply L.contDiffAt_symm hY
    · rw [hLi]
      exact hD
    · rw [hLi]
      exact hFa
  have heq : g =ᶠ[nhds (y, h)] fun z => (L.symm z).1 := by
    have hstrip : IsOpen {z : E × ℝ | |z.2| < ρ} := isOpen_lt continuous_snd.abs continuous_const
    filter_upwards [L.open_target.mem_nhds hY, hstrip.mem_nhds hh] with z hz hzstrip
    have hpre : F (L.symm z) = z := L.right_inv hz
    have hparam : (L.symm z).2 = z.2 := by
      simpa only [F] using congrArg Prod.snd hpre
    have hfirst : f ((L.symm z).1, z.2) = z.1 := by
      have hfirst := congrArg Prod.fst hpre
      change f ((L.symm z).1, (L.symm z).2) = z.1 at hfirst
      rw [hparam] at hfirst
      exact hfirst
    apply hinj z.2 hzstrip
    change f (g (z.1, z.2), z.2) = f ((L.symm z).1, z.2)
    rw [hri z.1 z.2 hzstrip, hfirst]
  exact (contDiffAt_fst.comp (y, h) hLs).congr_of_eventuallyEq heq

end

end WeightedCalderon.Profile
