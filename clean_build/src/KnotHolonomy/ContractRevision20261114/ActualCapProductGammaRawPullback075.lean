import KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
import KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicSmoothAction075

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler/guard0.

The SAME existing sigma : Multiplicative(ZMod n) ->* Homeomorph of the
literal cap interior has positive generator P, including n=1 and axis.
Its C-infinity is already produced by015. Here raw tangent forms on the
OLD012 product carrier acquire the COVARIANT inverse-pair pullback:
  R(g) alpha = (sigma(g inverse))^* alpha.
The inverse on the BASE is explicit, not a reversal of original +1 clock.
Composition and inverse-pair laws are derived from actual mfderiv chain
and the existing MonoidHom laws. No new field germ/connection, fibre chi,
Module structure, eigenlabel or SOURCE smoothness assumption is introduced.
This is not S.nativeD nor yet the smooth/subcomplex or physical associated
bundle action. D naturality, fibre representation and measure are later.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualCapProductGammaRawPullback075
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicSmoothAction075
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorCyclicHcComplexRepresentation074

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

private def rawPullback (k : ℕ) (f : ActualCapInterior x d n hn → ActualCapInterior x d n hn)
    (α : CapProductRawForm x d n hn k) : CapProductRawForm x d n hn k := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact fun p => (α (f p)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f p)

private theorem rawPullback_comp (k : ℕ)
    (f h : ActualCapInterior x d n hn → ActualCapInterior x d n hn)
    (hf : letI := capInteriorEuclideanChartedSpace x d n hn
      MDifferentiable 𝓘(ℝ,E4) 𝓘(ℝ,E4) f)
    (hh : letI := capInteriorEuclideanChartedSpace x d n hn
      MDifferentiable 𝓘(ℝ,E4) 𝓘(ℝ,E4) h)
    (α : CapProductRawForm x d n hn k) :
    rawPullback x d n hn k h (rawPullback x d n hn k f α) =
      rawPullback x d n hn k (f ∘ h) α := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  funext p
  have hchain : mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (f ∘ h) p =
      (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (h p)).comp
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) h p) :=
    mfderiv_comp p (hf (h p)) (hh p)
  let A : TangentSpace 𝓘(ℝ,E4) (f (h p)) [⋀^Fin k]→L[ℝ] AdjointModel := α (f (h p))
  apply ContinuousAlternatingMap.ext
  intro v
  change A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (h p)
      (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) h p (v i))) =
    A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (f ∘ h) p (v i))
  apply congrArg (fun u : Fin k → TangentSpace 𝓘(ℝ,E4) (f (h p)) => A u)
  funext i
  have he := congrArg (fun L : TangentSpace 𝓘(ℝ,E4) p →L[ℝ]
      TangentSpace 𝓘(ℝ,E4) (f (h p)) => L (v i)) hchain
  change mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (f ∘ h) p (v i) =
    mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) f (h p)
      (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) h p (v i)) at he
  exact he.symm

private theorem rawPullback_id (k : ℕ) (α : CapProductRawForm x d n hn k) :
    rawPullback x d n hn k id α = α := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  funext p
  let A : TangentSpace 𝓘(ℝ,E4) p [⋀^Fin k]→L[ℝ] AdjointModel := α p
  apply ContinuousAlternatingMap.ext
  intro v
  change A (fun i => mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) id p (v i)) = A v
  apply congrArg (fun u : Fin k → TangentSpace 𝓘(ℝ,E4) p => A u)
  funext i
  have hid : mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (@id (ActualCapInterior x d n hn)) p =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,E4) p) := mfderiv_id
  exact congrArg (fun L : TangentSpace 𝓘(ℝ,E4) p →L[ℝ]
    TangentSpace 𝓘(ℝ,E4) p => L (v i)) hid

/-- Bare BASE inverse pullback on exactly the old raw product carrier.
No coefficient character or Module structure is asserted. -/
def capProductGammaRawPullback (k : ℕ) (g : Multiplicative (ZMod n))
    (α : CapProductRawForm x d n hn k) : CapProductRawForm x d n hn k :=
  rawPullback x d n hn k
    (capInteriorCyclicHomeomorphRepresentation x d n hn (g⁻¹)) α

/-- The inverse-pair convention gives a genuine COVARIANT action law,
not an unexplained exchange of contravariant factors. Holds for ALL raw
forms in every degree; test-form smoothness is not needed for these laws. -/
theorem capProductGammaRawPullback_laws (k : ℕ) :
    (∀ α : CapProductRawForm x d n hn k,
      capProductGammaRawPullback x d n hn k 1 α = α) ∧
    (∀ (g h : Multiplicative (ZMod n)) (α : CapProductRawForm x d n hn k),
      capProductGammaRawPullback x d n hn k (g * h) α =
        capProductGammaRawPullback x d n hn k g
          (capProductGammaRawPullback x d n hn k h α)) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let σ := capInteriorCyclicHomeomorphRepresentation x d n hn
  constructor
  · intro α
    have h1 : (σ (1⁻¹) : ActualCapInterior x d n hn → ActualCapInterior x d n hn) = id := by
      have he : σ (1⁻¹) = 1 := by rw [inv_one,σ.map_one]
      exact congrArg (fun e : ActualCapInterior x d n hn ≃ₜ ActualCapInterior x d n hn =>
        (e : ActualCapInterior x d n hn → ActualCapInterior x d n hn)) he
    change rawPullback x d n hn k (σ (1⁻¹)) α = α
    rw [h1]
    exact rawPullback_id x d n hn k α
  · intro g h α
    have hcomp : (σ ((g * h)⁻¹) : ActualCapInterior x d n hn → ActualCapInterior x d n hn) =
        (σ (h⁻¹)) ∘ (σ (g⁻¹)) := by
      funext p
      change σ ((g * h)⁻¹) p = σ (h⁻¹) (σ (g⁻¹) p)
      rw [mul_inv_rev,σ.map_mul,Homeomorph.mul_apply]
    have hgSmooth : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (σ (g⁻¹)) :=
      capInteriorCyclicHomeomorphRepresentation_contMDiff x d n hn (g⁻¹)
    have hhSmooth : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ (σ (h⁻¹)) :=
      capInteriorCyclicHomeomorphRepresentation_contMDiff x d n hn (h⁻¹)
    change rawPullback x d n hn k (σ ((g * h)⁻¹)) α =
      rawPullback x d n hn k (σ (g⁻¹)) (rawPullback x d n hn k (σ (h⁻¹)) α)
    rw [hcomp]
    exact (rawPullback_comp x d n hn k (σ (h⁻¹)) (σ (g⁻¹))
      (hhSmooth.mdifferentiable (by simp)) (hgSmooth.mdifferentiable (by simp)) α).symm

/-- Both actual inverse-pair identities follow from the SAME action laws.
This is an intrinsic tangent-CAM equality, not just cohomology or trace. -/
theorem capProductGammaRawPullback_inverse (k : ℕ)
    (g : Multiplicative (ZMod n)) (α : CapProductRawForm x d n hn k) :
    capProductGammaRawPullback x d n hn k g
      (capProductGammaRawPullback x d n hn k (g⁻¹) α) = α ∧
    capProductGammaRawPullback x d n hn k (g⁻¹)
      (capProductGammaRawPullback x d n hn k g α) = α := by
  have h := capProductGammaRawPullback_laws x d n hn k
  constructor
  · calc
      _ = capProductGammaRawPullback x d n hn k (g * g⁻¹) α := (h.2 g (g⁻¹) α).symm
      _ = capProductGammaRawPullback x d n hn k 1 α := by rw [mul_inv_cancel]
      _ = α := h.1 α
  · calc
      _ = capProductGammaRawPullback x d n hn k (g⁻¹ * g) α := (h.2 (g⁻¹) g α).symm
      _ = capProductGammaRawPullback x d n hn k 1 α := by rw [inv_mul_cancel]
      _ = α := h.1 α

end KnotHolonomy.ContractRevision20261114.ActualCapProductGammaRawPullback075
