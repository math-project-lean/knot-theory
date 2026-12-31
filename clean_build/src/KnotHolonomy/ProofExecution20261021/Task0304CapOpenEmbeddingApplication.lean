import KnotHolonomy.ProofExecution20261021.Task0304SamePacketExistingGeometryReuse
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle
import KnotHolonomy.ProofExecution20261021.Task0304SameSigmaControlledPhysicalChart
import KnotHolonomy.Handoff20261011.ClassicalGenusComparison
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

open Set Function _root_.Topology
open scoped _root_.Topology Manifold ContDiff

noncomputable section
universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304CapOpenEmbeddingApplication

open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304SamePacketExistingGeometryReuse Task0304SameSigmaControlledPhysicalChart

/-- Transport the given interior chart through its actual strict-cap domain.
The hOpen input is private: the public application below derives it from the
same literal physical packet. No outside-target inverse value is identified. -/
private theorem strict_cap_chart_on_same_sigma
    (S : CompactOrientedSurface.{v}) (f : S.core.carrier → ℝ) (hf : Continuous f)
    (d : ℝ) (K : Set E4) (i : S.core.carrier → E4)
    (hmem : ∀ x : ↥({p : S.core.carrier | f p < d}), i x.val ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding
      (fun x : ↥({p : S.core.carrier | f p < d}) => (⟨i x.val,hmem x⟩ : ↥K)))
    (chi : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
    (hstrict : ∀ x ∈ chi.source, f x.val < d)
    (p : SurfaceInterior S.core.carrier) (hp : p ∈ chi.source) :
    ∃ chiSigma : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
      chiSigma.target = chi.target ∧
      (∀ y ∈ chi.target, (chiSigma.symm y).down.val = i (chi.symm y).val) ∧
      (∀ x ∈ chi.source, ∃ hx : i x.val ∈ K,
        (ULift.up (⟨i x.val,hx⟩ : ↥K) : ULift.{u} ↥K) ∈ chiSigma.source ∧
        chiSigma (ULift.up (⟨i x.val,hx⟩ : ↥K) : ULift.{u} ↥K) = chi x) := by
  let FI : Set S.core.carrier := {x | f x < d}
  let X : TopologicalSpace.Opens (SurfaceInterior S.core.carrier) :=
    ⟨{x | f x.val < d},isOpen_lt (hf.comp continuous_subtype_val) continuous_const⟩
  let j : X → ↥FI := fun x => ⟨x.val.val,x.property⟩
  have hraw : _root_.Topology.IsOpenEmbedding (Subtype.val : ↥FI → S.core.carrier) :=
    (isOpen_lt hf continuous_const).isOpenEmbedding_subtypeVal
  have hX : _root_.Topology.IsOpenEmbedding
      (Subtype.val : X → SurfaceInterior S.core.carrier) :=
    X.isOpen.isOpenEmbedding_subtypeVal
  have hcomp : _root_.Topology.IsOpenEmbedding (fun x : X => (x.val.val : S.core.carrier)) :=
    interior_inclusion_isOpenEmbedding.comp hX
  have hj : _root_.Topology.IsOpenEmbedding j :=
    _root_.Topology.IsOpenEmbedding.of_comp j hraw hcomp
  let g : X → E4 := fun x => i x.val.val
  let hmemX : ∀ x : X, g x ∈ K := fun x => hmem (j x)
  have hopenX : _root_.Topology.IsOpenEmbedding (fun x : X => (⟨g x,hmemX x⟩ : ↥K)) := by
    simpa only [g,hmemX,j,Function.comp_def] using! hopen.comp hj
  have hn : Nonempty X := ⟨⟨p,hstrict p hp⟩⟩
  let chiI : OpenPartialHomeomorph X Plane := chi.subtypeRestr hn
  have htarget : chiI.target = chi.target := by
    apply Set.Subset.antisymm (chi.subtypeRestr_target_subset hn)
    intro y hy
    let x : X := ⟨chi.symm y,hstrict _ (chi.map_target hy)⟩
    have hx : (x : SurfaceInterior S.core.carrier) ∈ chi.source := chi.map_target hy
    have hh := chi.map_subtype_source hn (x := x) hx
    simpa only [x,chi.right_inv hy] using hh
  have hthin := given_parameter_chart_on_same_physical_sigma.{u,v}
    X K g hmemX hopenX chiI (⟨p,hstrict p hp⟩ : X)
  dsimp only at hthin
  obtain ⟨chiSigma,hSigmaTarget,hSigmaInverse,hSigmaSource⟩ := hthin
  refine ⟨chiSigma,hSigmaTarget.trans htarget,?_,?_⟩
  · intro y hy
    have hyI : y ∈ chiI.target := htarget.symm ▸ hy
    have hval : (chiI.symm y : SurfaceInterior S.core.carrier) = chi.symm y :=
      chi.subtypeRestr_symm_apply hn hyI
    rw [hSigmaInverse y]
    change i (chiI.symm y).val.val = i (chi.symm y).val
    rw [hval]
  · intro x hx
    let xI : X := ⟨x,hstrict x hx⟩
    have hxI : xI ∈ chiI.source := by
      simpa only [chiI,OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage,xI] using! hx
    have heval : chiI xI = chi x := rfl
    refine ⟨hmemX xI,?_⟩
    have hh := hSigmaSource xI hxI
    simpa only [heval,g,xI] using! hh

/-- The exact positive-rechart certificate forces the original inverse parameter
map to be immersive. No immersion assumption on the interior inclusion is used. -/
private theorem actual_positive_cap_ambient_good
    (S : CompactOrientedSurface.{v}) (i : S.core.carrier → E4)
    (hi : ContMDiff boundaryModel 𝓘(ℝ,E4) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv boundaryModel 𝓘(ℝ,E4) i x))
    (chi : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
    (native : OpenPartialHomeomorph S.core.carrier HalfPlane)
    (hnative : native ∈ S.core.orientation.charts)
    (hsmooth : ContMDiffOn ordinaryModel ordinaryModel ∞ chi.symm chi.target)
    (hsource : ∀ x ∈ chi.source, x.val ∈ native.source)
    (hpositive : ∀ y ∈ chi.target, 0 < LinearMap.det (fderiv ℝ
      (fun z : Plane => native.extend boundaryModel (chi.symm z).val) y).toLinearMap) :
    ∀ y ∈ chi.target,
      ContDiffAt ℝ ∞ (fun z : Plane => i (chi.symm z).val) y ∧
      Function.Injective (fderiv ℝ (fun z : Plane => i (chi.symm z).val) y) := by
  intro y hy
  let IP := 𝓘(ℝ,Plane)
  let IE := 𝓘(ℝ,E4)
  let h : Plane → S.core.carrier := fun z => (chi.symm z).val
  let C : Plane → Plane := fun z => native.extend boundaryModel (h z)
  let G : Plane → E4 := fun z => i (h z)
  have hchi : ContMDiffAt IP ordinaryModel ∞ chi.symm y :=
    hsmooth.contMDiffAt (chi.open_target.mem_nhds hy)
  have hh : ContMDiffAt IP boundaryModel ∞ h y :=
    (interior_inclusion_contMDiff (S := S.core.carrier)).contMDiffAt.comp y hchi
  have heone : native ∈ IsManifold.maximalAtlas boundaryModel 1 S.core.carrier :=
    IsManifold.maximalAtlas_subset_of_le (by simp) (S.core.orientation.smooth hnative)
  have hpt : h y ∈ native.source := hsource _ (chi.map_target hy)
  have hemd : MDifferentiableAt boundaryModel IP (native.extend boundaryModel) (h y) :=
    native.mdifferentiableAt_extend heone hpt
  have hhmd := hh.mdifferentiableAt (by simp)
  have hCchain : mfderiv IP IP C y =
      (mfderiv boundaryModel IP (native.extend boundaryModel) (h y)).comp
        (mfderiv IP boundaryModel h y) := by
    simpa only [C,Function.comp_def] using! mfderiv_comp y hemd hhmd
  have hdet : LinearMap.det (fderiv ℝ C y).toLinearMap ≠ 0 := ne_of_gt (hpositive y hy)
  have hker : (fderiv ℝ C y).toLinearMap.ker = ⊥ := by
    by_contra hne
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
  have hCf : Function.Injective (fderiv ℝ C y) := LinearMap.ker_eq_bot.mp hker
  let A := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  let TC := NormedSpace.fromTangentSpace (𝕜 := ℝ) (C y)
  have hCmfd : mfderiv IP IP C y = TC.symm.toContinuousLinearMap.comp
      ((fderiv ℝ C y).comp A.toContinuousLinearMap) := by
    simpa only [IP,A,TC] using! (mfderiv_eq_fderiv (𝕜 := ℝ) (f := C) (x := y))
  have hCm : Function.Injective (mfderiv IP IP C y) := by
    intro a b hab
    rw [hCmfd] at hab
    change TC.symm ((fderiv ℝ C y) (A a)) = TC.symm ((fderiv ℝ C y) (A b)) at hab
    exact A.injective (hCf (TC.symm.injective hab))
  have hhInj : Function.Injective (mfderiv IP boundaryModel h y) := by
    intro a b hab
    apply hCm
    rw [hCchain]
    exact congrArg (mfderiv boundaryModel IP (native.extend boundaryModel) (h y)) hab
  have hGm : ContMDiffAt IP IE ∞ G y := hi.contMDiffAt.comp y hh
  have hGchain : mfderiv IP IE G y =
      (mfderiv boundaryModel IE i (h y)).comp (mfderiv IP boundaryModel h y) := by
    simpa only [G,Function.comp_def] using!
      mfderiv_comp y (hi.contMDiffAt.mdifferentiableAt (by simp)) hhmd
  have hGmInj : Function.Injective (mfderiv IP IE G y) := by
    rw [hGchain]
    exact (hinj (h y)).comp hhInj
  let TG := NormedSpace.fromTangentSpace (𝕜 := ℝ) (G y)
  have hGmfd : mfderiv IP IE G y = TG.symm.toContinuousLinearMap.comp
      ((fderiv ℝ G y).comp A.toContinuousLinearMap) := by
    simpa only [IP,IE,A,TG] using! (mfderiv_eq_fderiv (𝕜 := ℝ) (f := G) (x := y))
  have hGfInj : Function.Injective (fderiv ℝ G y) := by
    intro a b hab
    have hAa : A.toContinuousLinearMap (A.symm a) = a := A.apply_symm_apply a
    have hAb : A.toContinuousLinearMap (A.symm b) = b := A.apply_symm_apply b
    have hm : mfderiv IP IE G y (A.symm a) = mfderiv IP IE G y (A.symm b) := by
      rw [hGmfd]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hAa,hAb]
      simpa only [TG,IE] using! congrArg TG.symm hab
    exact A.symm.injective (hGmInj hm)
  exact ⟨hGm.contDiffAt,hGfInj⟩

/-- Ambient goodness transfers only on the actual target, where the chosen
inverse agrees with the given original inverse. -/
private theorem preserve_cap_ambient_good
    (K : Set E4) (S : CompactOrientedSurface.{v}) (i : S.core.carrier → E4)
    (chi : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
    (chiSigma : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
    (htarget : chiSigma.target = chi.target)
    (hinverse : ∀ y ∈ chi.target, (chiSigma.symm y).down.val = i (chi.symm y).val)
    (hgood : ∀ y ∈ chi.target,
      ContDiffAt ℝ ∞ (fun z : Plane => i (chi.symm z).val) y ∧
      Function.Injective (fderiv ℝ (fun z : Plane => i (chi.symm z).val) y)) :
    ∀ y ∈ chiSigma.target,
      ContDiffAt ℝ ∞ (fun z : Plane => (chiSigma.symm z).down.val) y ∧
      Function.Injective (fderiv ℝ (fun z : Plane => (chiSigma.symm z).down.val) y) := by
  intro y hy
  have hy0 : y ∈ chi.target := htarget ▸ hy
  have heq : (fun z : Plane => (chiSigma.symm z).down.val) =ᶠ[𝓝 y]
      (fun z : Plane => i (chi.symm z).val) := by
    filter_upwards [chi.open_target.mem_nhds hy0] with z hz
    exact hinverse z hz
  have hc := (hgood y hy0).1.congr_of_eventuallyEq heq
  have hd : fderiv ℝ (fun z : Plane => (chiSigma.symm z).down.val) y =
      fderiv ℝ (fun z : Plane => i (chi.symm z).val) y := heq.fderiv_eq
  refine ⟨hc,?_⟩
  rw [hd]
  exact (hgood y hy0).2

/-- Apply the actual topological supplier and the actual normalization
certificate to obtain a controlled, ambient-good cap chart on the same Sigma. -/
private theorem strict_good_cap_chart_on_same_sigma
    (S : CompactOrientedSurface.{v}) (f : S.core.carrier → ℝ) (hf : Continuous f)
    (d : ℝ) (K : Set E4) (i : S.core.carrier → E4)
    (hi : ContMDiff boundaryModel 𝓘(ℝ,E4) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv boundaryModel 𝓘(ℝ,E4) i x))
    (hmem : ∀ x : ↥({p : S.core.carrier | f p < d}), i x.val ∈ K)
    (hopen : _root_.Topology.IsOpenEmbedding
      (fun x : ↥({p : S.core.carrier | f p < d}) => (⟨i x.val,hmem x⟩ : ↥K)))
    (chi : OpenPartialHomeomorph (SurfaceInterior S.core.carrier) Plane)
    (native : OpenPartialHomeomorph S.core.carrier HalfPlane)
    (hnative : native ∈ S.core.orientation.charts)
    (hsmooth : ContMDiffOn ordinaryModel ordinaryModel ∞ chi.symm chi.target)
    (hsource : ∀ x ∈ chi.source, x.val ∈ native.source)
    (hpositive : ∀ y ∈ chi.target, 0 < LinearMap.det (fderiv ℝ
      (fun z : Plane => native.extend boundaryModel (chi.symm z).val) y).toLinearMap)
    (hstrict : ∀ x ∈ chi.source, f x.val < d)
    (p : SurfaceInterior S.core.carrier) (hp : p ∈ chi.source) :
    ∃ chiSigma : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
      chiSigma.target = chi.target ∧
      (∀ y ∈ chi.target, (chiSigma.symm y).down.val = i (chi.symm y).val) ∧
      (∀ x ∈ chi.source, ∃ hx : i x.val ∈ K,
        (ULift.up (⟨i x.val,hx⟩ : ↥K) : ULift.{u} ↥K) ∈ chiSigma.source ∧
        chiSigma (ULift.up (⟨i x.val,hx⟩ : ↥K) : ULift.{u} ↥K) = chi x) ∧
      (∀ y ∈ chiSigma.target,
        ContDiffAt ℝ ∞ (fun z : Plane => (chiSigma.symm z).down.val) y ∧
        Function.Injective (fderiv ℝ (fun z : Plane => (chiSigma.symm z).down.val) y)) := by
  obtain ⟨chiSigma,hT,hInv,hSrc⟩ :=
    strict_cap_chart_on_same_sigma.{u,v} S f hf d K i hmem hopen chi hstrict p hp
  have hg := actual_positive_cap_ambient_good S i hi hinj chi native hnative hsmooth hsource hpositive
  exact ⟨chiSigma,hT,hInv,hSrc,preserve_cap_ambient_good K S i chi chiSigma hT hInv hg⟩

/-- Consume the given one physical packet, keeping its original K and witnesses.
The strict-cap open embeddings are obtained from the public literal-cover
supplier; they are not additional hypotheses of this application. -/
theorem given_one_packet_strict_cap_recharts_on_same_sigma
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) :
    let SF := physicalPositiveSurface m hm
    let FF := physicalPositiveSeifertSurface m hm
    let fF := initialRelativeFunction (S := SF.core.carrier)
    let fS := initialRelativeFunction (S := w.surface.core.carrier)
    ∀ (aF aS : ℝ), 0 < aF → 0 < aS →
    ∀ (TF TS : TopologicalSpace.Opens ℝ)
      (F : Circle × ↥(Icc (-1 : ℝ) 1) → E4)
      (GF : Circle × ↥TF → E4) (GS : Circle × ↥TS → E4),
    let iF : SF.core.carrier → E4 := fun x => (FF.embedding x : E4)
    let iS : w.surface.core.carrier → E4 := fun x => v.embedding x
    let RF : Set SF.core.carrier := {x | fF x ≤ 1 - aF}
    let RS : Set w.surface.core.carrier := {x | fS x ≤ 1 - aS}
    let K : Set E4 := (iF '' RF ∪ range F) ∪ iS '' RS
    _root_.Topology.IsEmbedding F →
    Disjoint (iS '' RS ∪ F '' {p | p.2.val ≤ -(1/2 : ℝ)})
      (iF '' RF ∪ F '' {p | (1/2 : ℝ) ≤ p.2.val}) →
    (∀ p x, F p = iF x → p.2.val = 1 ∧ fF x = 1 - aF) →
    (∀ p x, F p = iS x → p.2.val = -1 ∧ fS x = 1 - aS) →
    (∀ x, fF x = 1 - aF → iF x ∈ range GF ∧ iF x ∈ range F) →
    (∀ x, fS x = 1 - aS → iS x ∈ range GS ∧ iS x ∈ range F) →
    (∀ p, p.2.val = 1 → F p ∈ range GF ∧ F p ∈ iF '' RF) →
    (∀ p, p.2.val = -1 → F p ∈ range GS ∧ F p ∈ iS '' RS) →
    (∀ p, GS p ∈ K) → (∀ p, GF p ∈ K) →
    let Sigma : Type u := ULift.{u} ↥K
    let iSigma : Sigma → E4 := fun x => x.down.val
    (∀ (chiF : OpenPartialHomeomorph (SurfaceInterior SF.core.carrier) Plane)
      (nativeF : OpenPartialHomeomorph SF.core.carrier HalfPlane),
      nativeF ∈ SF.core.orientation.charts →
      ContMDiffOn ordinaryModel ordinaryModel ∞ chiF.symm chiF.target →
      (∀ x ∈ chiF.source, x.val ∈ nativeF.source) →
      (∀ y ∈ chiF.target, 0 < LinearMap.det (fderiv ℝ
        (fun z : Plane => nativeF.extend boundaryModel (chiF.symm z).val) y).toLinearMap) →
      (∀ x ∈ chiF.source, fF x.val < 1 - aF) →
      ∀ (pF : SurfaceInterior SF.core.carrier), pF ∈ chiF.source →
      ∃ chiSigmaF : OpenPartialHomeomorph Sigma Plane,
        chiSigmaF.target = chiF.target ∧
        (∀ y ∈ chiF.target, iSigma (chiSigmaF.symm y) = iF (chiF.symm y).val) ∧
        (∀ x ∈ chiF.source, ∃ hx : iF x.val ∈ K,
          (ULift.up (⟨iF x.val,hx⟩ : ↥K) : Sigma) ∈ chiSigmaF.source ∧
          chiSigmaF (ULift.up (⟨iF x.val,hx⟩ : ↥K) : Sigma) = chiF x) ∧
        (∀ y ∈ chiSigmaF.target,
          ContDiffAt ℝ ∞ (fun z : Plane => iSigma (chiSigmaF.symm z)) y ∧
          Function.Injective (fderiv ℝ (fun z : Plane => iSigma (chiSigmaF.symm z)) y))) ∧
    (∀ (chiS : OpenPartialHomeomorph (SurfaceInterior w.surface.core.carrier) Plane)
      (nativeS : OpenPartialHomeomorph w.surface.core.carrier HalfPlane),
      nativeS ∈ w.surface.core.orientation.charts →
      ContMDiffOn ordinaryModel ordinaryModel ∞ chiS.symm chiS.target →
      (∀ x ∈ chiS.source, x.val ∈ nativeS.source) →
      (∀ y ∈ chiS.target, 0 < LinearMap.det (fderiv ℝ
        (fun z : Plane => nativeS.extend boundaryModel (chiS.symm z).val) y).toLinearMap) →
      (∀ x ∈ chiS.source, fS x.val < 1 - aS) →
      ∀ (pS : SurfaceInterior w.surface.core.carrier), pS ∈ chiS.source →
      ∃ chiSigmaS : OpenPartialHomeomorph Sigma Plane,
        chiSigmaS.target = chiS.target ∧
        (∀ y ∈ chiS.target, iSigma (chiSigmaS.symm y) = iS (chiS.symm y).val) ∧
        (∀ x ∈ chiS.source, ∃ hx : iS x.val ∈ K,
          (ULift.up (⟨iS x.val,hx⟩ : ↥K) : Sigma) ∈ chiSigmaS.source ∧
          chiSigmaS (ULift.up (⟨iS x.val,hx⟩ : ↥K) : Sigma) = chiS x) ∧
        (∀ y ∈ chiSigmaS.target,
          ContDiffAt ℝ ∞ (fun z : Plane => iSigma (chiSigmaS.symm z)) y ∧
          Function.Injective (fderiv ℝ (fun z : Plane => iSigma (chiSigmaS.symm z)) y))) := by
  dsimp only
  intro aF aS haF haS TF TS F GF GS hF hKK hFx hFy cutF cutS endF endS hmemS hmemF
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let fS := initialRelativeFunction (S := w.surface.core.carrier)
  let iF : SF.core.carrier → E4 := fun x => (FF.embedding x : E4)
  let iS : w.surface.core.carrier → E4 := fun x => v.embedding x
  let RF : Set SF.core.carrier := {x | fF x ≤ 1 - aF}
  let RS : Set w.surface.core.carrier := {x | fS x ≤ 1 - aS}
  let K : Set E4 := (iF '' RF ∪ range F) ∪ iS '' RS
  have hi : _root_.Topology.IsEmbedding iF :=
    _root_.Topology.IsEmbedding.subtypeVal.comp FF.embedding.isEmbedding
  have hj : _root_.Topology.IsEmbedding iS := v.embedding.isEmbedding
  have hRF : IsCompact RF :=
    (isClosed_le fF.contMDiff.continuous continuous_const).isCompact
  have hRS : IsCompact RS :=
    (isClosed_le fS.contMDiff.continuous continuous_const).isCompact
  have hci : IsClosed (iF '' RF) := (hRF.image hi.continuous).isClosed
  have hcj : IsClosed (iS '' RS) := (hRS.image hj.continuous).isClosed
  have hcF : IsClosed (range F) := (isCompact_range hF.continuous).isClosed
  have hdis : Disjoint (iF '' RF) (iS '' RS) :=
    hKK.symm.mono (by intro x hx; exact Or.inl hx) (by intro x hx; exact Or.inl hx)
  obtain ⟨hFI,hSI,hAI,hopenFI,hopenSI,_,_⟩ :=
    same_packet_literal_interior_cover fF fS (1 - aF) (1 - aS) iF iS F GS GF
      hi hj hF hci hcj hcF hdis hFx hFy cutF cutS endF endS hmemS hmemF
  let IE := 𝓘(ℝ,E4)
  letI : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩
  have hsphere : ContMDiff (𝓡 3) IE ∞ ((↑) : S3 → E4) :=
    contMDiff_coe_sphere
  have hiSmooth : ContMDiff boundaryModel IE ∞ iF := by
    simpa only [iF,Function.comp_def] using! hsphere.comp FF.embedding.contMDiff
  have hiInj : ∀ x, Function.Injective (mfderiv boundaryModel IE iF x) := by
    intro x
    have hc : mfderiv boundaryModel IE iF x =
        (mfderiv (𝓡 3) IE ((↑) : S3 → E4) (FF.embedding x)).comp
          (mfderiv boundaryModel (𝓡 3) FF.embedding x) := by
      simpa only [iF,Function.comp_def] using!
        mfderiv_comp x (hsphere.contMDiffAt.mdifferentiableAt (by simp))
          (FF.embedding.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    rw [hc]
    exact (mfderiv_coe_sphere_injective (n := 3) (FF.embedding x)).comp
      (FF.embedding.isImmersion.mfderiv_injective (by simp) x)
  have hjSmooth : ContMDiff boundaryModel IE ∞ iS := v.embedding.contMDiff
  have hjInj : ∀ x, Function.Injective (mfderiv boundaryModel IE iS x) :=
    fun x => v.embedding.isImmersion.mfderiv_injective (by simp) x
  constructor
  · intro chiF nativeF hnativeF hsmoothF hsourceF hpositiveF hstrictF pF hpF
    exact strict_good_cap_chart_on_same_sigma.{u,0} SF fF fF.contMDiff.continuous
      (1 - aF) K iF hiSmooth hiInj hFI hopenFI chiF nativeF hnativeF
      hsmoothF hsourceF hpositiveF hstrictF pF hpF
  · intro chiS nativeS hnativeS hsmoothS hsourceS hpositiveS hstrictS pS hpS
    exact strict_good_cap_chart_on_same_sigma.{u,u} w.surface fS fS.contMDiff.continuous
      (1 - aS) K iS hjSmooth hjInj hSI hopenSI chiS nativeS hnativeS
      hsmoothS hsourceS hpositiveS hstrictS pS hpS

end KnotHolonomy.ProofExecution20261021.Task0304CapOpenEmbeddingApplication
