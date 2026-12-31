import KnotHolonomy.ProofExecution20261113.OriginalActualNormalFramesGiveSmoothBaseAndCircleChanges
import KnotHolonomy.ProofExecution20261113.OriginalMatchingNormalLiftsGiveSmoothChartTransitions

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology ContDiff Manifold Matrix
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open CompatibleCover NormalCone
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalActualNormalFramesGiveSmoothBaseAndCircleChanges
open OriginalMatchingNormalLiftsGiveSmoothChartTransitions

namespace KnotHolonomy.ProofExecution20261113.OriginalMatchingLiftsGiveActualSmoothProductChartChanges

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

private theorem assembleOpen
    (D R : Set (Model 2 × Model 2))
    (F H : Model 2 × Model 2 → Model 2 × Model 2)
    (hd : IsOpen D) (hr : IsOpen R)
    (hDR : MapsTo F D R) (hRD : MapsTo H R D)
    (hleft : ∀ p ∈ D, H (F p) = p)
    (hright : ∀ p ∈ R, F (H p) = p)
    (hF : ContDiffOn ℝ ∞ F D) (hH : ContDiffOn ℝ ∞ H R) :
    ∃ e : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2),
      e.source = D ∧ e.target = R ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p, e p = F p) ∧ (∀ p, e.symm p = H p) := by
  let e : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2) :=
    { toPartialEquiv := {
        toFun := F
        invFun := H
        source := D
        target := R
        map_source' := hDR
        map_target' := hRD
        left_inv' := hleft
        right_inv' := hright }
      open_source := hd
      open_target := hr
      continuousOn_toFun := hF.continuousOn
      continuousOn_invFun := hH.continuousOn }
  exact ⟨e, rfl, rfl, hF, hH, fun _ => rfl, fun _ => rfl⟩

private theorem productMaps
    (b : OpenPartialHomeomorph (Model 2) (Model 2))
    (V : Set (Model 2)) (f i : Model 2 × Model 2 → Model 2)
    (hif : ∀ y v, i (y, f (y, v)) = v)
    (hfi : ∀ y v, f (y, i (y, v)) = v)
    (hb : ContDiffOn ℝ ∞ b b.source)
    (hbi : ContDiffOn ℝ ∞ b.symm b.target)
    (hV : IsOpen V) (hsub : V ⊆ b.source)
    (hf : ContDiffOn ℝ ∞ f (V ×ˢ (univ : Set (Model 2))))
    (hi : ContDiffOn ℝ ∞ i (V ×ˢ (univ : Set (Model 2)))) :
    ∃ e : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2),
      e.source = V ×ˢ (univ : Set (Model 2)) ∧
      e.target = (b.target ∩ b.symm ⁻¹' V) ×ˢ (univ : Set (Model 2)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p, e p = (b p.1, f p)) ∧
      (∀ p, e.symm p =
        (b.symm p.1, i (b.symm p.1, p.2))) := by
  let U := b.target ∩ b.symm ⁻¹' V
  let D := V ×ˢ (univ : Set (Model 2))
  let R := U ×ˢ (univ : Set (Model 2))
  have ho : IsOpen U := b.isOpen_inter_preimage_symm hV
  have hd : IsOpen D := hV.prod isOpen_univ
  have hr : IsOpen R := ho.prod isOpen_univ
  let F : Model 2 × Model 2 → Model 2 × Model 2 :=
    fun p => (b p.1, f p)
  let J : Model 2 × Model 2 → Model 2 × Model 2 :=
    fun p => (b.symm p.1, p.2)
  let H : Model 2 × Model 2 → Model 2 × Model 2 :=
    fun p => (b.symm p.1, i (b.symm p.1, p.2))
  have hDR : MapsTo F D R := by
    intro p hp
    have hs := hsub hp.1
    have hm : b.symm (b p.1) ∈ V := by
      rw [b.left_inv hs]
      exact hp.1
    exact ⟨⟨b.map_source hs, hm⟩, mem_univ _⟩
  have hRD : MapsTo H R D := fun _ hp => ⟨hp.1.2, mem_univ _⟩
  have hJD : MapsTo J R D := fun _ hp => ⟨hp.1.2, mem_univ _⟩
  have hleft (p : Model 2 × Model 2) (hp : p ∈ D) : H (F p) = p := by
    change (b.symm (b p.1), i (b.symm (b p.1), f p)) = p
    rw [b.left_inv (hsub hp.1)]
    exact Prod.ext rfl (hif p.1 p.2)
  have hright (p : Model 2 × Model 2) (hp : p ∈ R) : F (H p) = p := by
    change (b (b.symm p.1), f (b.symm p.1, i (b.symm p.1, p.2))) = p
    exact Prod.ext (b.right_inv hp.1.1) (hfi (b.symm p.1) p.2)
  have hfstD : ContDiffOn ℝ ∞ (Prod.fst : Model 2 × Model 2 → Model 2) D :=
    contDiff_fst.contDiffOn
  have hfstR : ContDiffOn ℝ ∞ (Prod.fst : Model 2 × Model 2 → Model 2) R :=
    contDiff_fst.contDiffOn
  have hfstDS : MapsTo (Prod.fst : Model 2 × Model 2 → Model 2) D b.source :=
    fun _ hp => hsub hp.1
  have hfstRT : MapsTo (Prod.fst : Model 2 × Model 2 → Model 2) R b.target :=
    fun _ hp => hp.1.1
  have hfirst : ContDiffOn ℝ ∞
      (fun p : Model 2 × Model 2 => b p.1) D :=
    hb.comp hfstD hfstDS
  have hback : ContDiffOn ℝ ∞
      (fun p : Model 2 × Model 2 => b.symm p.1) R :=
    hbi.comp hfstR hfstRT
  have hsndR : ContDiffOn ℝ ∞ (Prod.snd : Model 2 × Model 2 → Model 2) R :=
    contDiff_snd.contDiffOn
  have hJ : ContDiffOn ℝ ∞ J R := hback.prodMk hsndR
  have hF : ContDiffOn ℝ ∞ F D := hfirst.prodMk hf
  have hiJ : ContDiffOn ℝ ∞ (i ∘ J) R := hi.comp hJ hJD
  have hH : ContDiffOn ℝ ∞ H R := hback.prodMk hiJ
  exact assembleOpen D R F H hd hr hDR hRD hleft hright hF hH

/-- Preserve the full normal plane while restricting the base to V.
The target condition uses the inverse chart, so the inverse coefficient
is evaluated on V even when the two base coordinates are different. -/
private theorem productChange
    (b : OpenPartialHomeomorph (Model 2) (Model 2))
    (V : Set (Model 2)) (h : Model 2 → Circle)
    (x z w : Model 2)
    (hb : ContDiffOn ℝ ∞ b b.source)
    (hbi : ContDiffOn ℝ ∞ b.symm b.target)
    (hV : IsOpen V) (hx : x ∈ V) (hsub : V ⊆ b.source)
    (hw : w = normalRotation (h x) z)
    (hf : ContDiffOn ℝ ∞
      (fun p : Model 2 × Model 2 => normalRotation (h p.1) p.2)
      (V ×ˢ (univ : Set (Model 2))))
    (hi : ContDiffOn ℝ ∞
      (fun p : Model 2 × Model 2 => normalRotation (h p.1)⁻¹ p.2)
      (V ×ˢ (univ : Set (Model 2)))) :
    ∃ e : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2),
      e.source = V ×ˢ (univ : Set (Model 2)) ∧
      e.target = (b.target ∩ b.symm ⁻¹' V) ×ˢ (univ : Set (Model 2)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p, e p = (b p.1, normalRotation (h p.1) p.2)) ∧
      (∀ p, e.symm p =
        (b.symm p.1, normalRotation (h (b.symm p.1))⁻¹ p.2)) ∧
      (x, z) ∈ e.source ∧ (b x, w) ∈ e.target ∧
      e (x, z) = (b x, w) ∧ e.symm (b x, w) = (x, z) ∧
      (∀ y ∈ V, e (y, 0) = (b y, 0) ∧ e.symm (b y, 0) = (y, 0)) ∧
      (∀ p ∈ e.source, ‖(e p).2‖ = ‖p.2‖ ∧ ((e p).2 = 0 ↔ p.2 = 0)) ∧
      (∀ p ∈ e.target, ‖(e.symm p).2‖ = ‖p.2‖ ∧ ((e.symm p).2 = 0 ↔ p.2 = 0)) := by
  let f : Model 2 × Model 2 → Model 2 := fun p => normalRotation (h p.1) p.2
  let i : Model 2 × Model 2 → Model 2 := fun p => normalRotation (h p.1)⁻¹ p.2
  have hif (y v : Model 2) : i (y, f (y, v)) = v := by
    change normalRotation (h y)⁻¹ (normalRotation (h y) v) = v
    rw [← normalRotation_mul, inv_mul_cancel, normalRotation_one]
  have hfi (y v : Model 2) : f (y, i (y, v)) = v := by
    change normalRotation (h y) (normalRotation (h y)⁻¹ v) = v
    rw [← normalRotation_mul, mul_inv_cancel, normalRotation_one]
  refine Exists.elim (productMaps b V f i hif hfi hb hbi hV hsub hf hi) ?_
  intro e hmaps
  have heq : ∀ p, e p = (b p.1, normalRotation (h p.1) p.2) :=
    hmaps.2.2.2.2.1
  have hieq : ∀ p, e.symm p =
      (b.symm p.1, normalRotation (h (b.symm p.1))⁻¹ p.2) :=
    hmaps.2.2.2.2.2
  have hxz : (x, z) ∈ e.source := by
    rw [hmaps.1]
    exact ⟨hx, mem_univ _⟩
  have he : e (x, z) = (b x, w) :=
    (heq (x, z)).trans (congrArg (fun u : Model 2 => (b x, u)) hw.symm)
  have htarget : (b x, w) ∈ e.target := by
    rw [← he]
    exact e.map_source hxz
  have hinv : e.symm (b x, w) = (x, z) := by
    rw [← he, e.left_inv hxz]
  have hrad (c : Circle) (v : Model 2) :
      ‖normalRotation c v‖ = ‖v‖ ∧ (normalRotation c v = 0 ↔ v = 0) := by
    refine ⟨normalRotation_norm c v, ?_⟩
    constructor
    · intro hv
      exact (normalRotation c).injective (hv.trans (map_zero (normalRotation c)).symm)
    · intro hv
      rw [hv, map_zero]
  refine ⟨e, hmaps.1, hmaps.2.1, hmaps.2.2.1, hmaps.2.2.2.1, heq, hieq, hxz,
    htarget, he, hinv, ?_, ?_, ?_⟩
  · intro y hy
    have hz : e (y, 0) = (b y, 0) := by
      rw [heq]
      exact Prod.ext rfl (map_zero (normalRotation (h y)))
    have hy0 : (y, 0) ∈ e.source := by
      rw [hmaps.1]
      exact ⟨hy, mem_univ _⟩
    exact ⟨hz, (congrArg e.symm hz.symm).trans (e.left_inv hy0)⟩
  · intro p _hp
    rw [heq]
    exact hrad (h p.1) p.2
  · intro p _hp
    rw [hieq]
    exact hrad (h (b.symm p.1))⁻¹ p.2

private theorem fiberIdentity :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (s t p : Completion.Surface d), p ∈ localBaseSet d t →
  ∀ (v u : Model 2) (c : Circle),
    u = normalRotation c v →
    normalCoordinates d t p (normalVector d s p v) = normalRotation c v →
    u = normalCoordinates d t p (normalVector d s p v) ∧
    normalVector d t p u = normalVector d s p v := by
  intro K d _G s t p hp v u c hu hv
  have he : u = normalCoordinates d t p (normalVector d s p v) := hu.trans hv.symm
  exact ⟨he, (congrArg (normalVector d t p) he).trans
    ((normalCoordinates_spec d t p hp).2.1 (normalVector d s p v))⟩

private theorem physicalChange
    (ν : ℕ) (V : Set (Model 2)) (b : Model 2 → Model 2)
    (C : Model 2 → Model 2 → Model 2)
    (e : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2))
    (hs : ∀ p ∈ e.source, p.1 ∈ V)
    (hb : ∀ p : Model 2 × Model 2, (e p).1 = b p.1)
    (hc : ∀ p ∈ e.source, coverMap ν (e p).2 = C p.1 (coverMap ν p.2)) :
    ∀ A B : Model 2 × Model 2 → Model 4,
      (∀ y ∈ V, ∀ u : Model 2, B (b y, C y u) = A (y, u)) →
      (∀ p ∈ e.source, B ((e p).1, coverMap ν (e p).2) =
        A (p.1, coverMap ν p.2)) ∧
      (∀ p ∈ e.target, A ((e.symm p).1, coverMap ν (e.symm p).2) =
        B (p.1, coverMap ν p.2)) := by
  intro A B hab
  have hphys (p : Model 2 × Model 2) (hp : p ∈ e.source) :
      B ((e p).1, coverMap ν (e p).2) = A (p.1, coverMap ν p.2) := by
    rw [hb p, hc p hp]
    exact hab p.1 (hs p hp) (coverMap ν p.2)
  refine ⟨hphys, ?_⟩
  intro p hp
  have hq := hphys (e.symm p) (e.map_target hp)
  rw [e.right_inv hp] at hq
  exact hq.symm

private theorem replaceLocalTail
    {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 A B : Prop}
    (h : P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ A) (last : B) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, last⟩

private theorem extendProduct
    {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 B : Prop}
    (h : P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13) (last : B) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧ P12 ∧ P13 ∧ B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2, last⟩

/-- The matching relation chooses a root on the full overlap near x.
This simultaneously provides the smooth product chart, its inverse,
and the two physical coordinate identities after projection. -/
theorem matchingLiftsGiveActualSmoothProductChartChanges :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (s t : Completion.Surface d) (x : Model 2),
    x ∈ (surfaceChart d s).source →
    surfaceChart d s x ∈ localBaseSet d t ∩ localBaseSet d s →
    let S := surfaceChart d s
    let T := surfaceChart d t
    let b := S.trans T.symm
    ∀ (ν : ℕ), 0 < ν →
    ∀ z w : Model 2,
      coverMap ν w = normalCoordinates d t (S x)
        (normalVector d s (S x) (coverMap ν z)) →
    ∃ (g : Model 2 → Circle) (V : Set (Model 2)) (h : Model 2 → Circle),
      IsOpen V ∧ x ∈ V ∧ V ⊆ b.source ∧
      ContDiffOn ℝ ∞ b b.source ∧ ContDiffOn ℝ ∞ b.symm b.target ∧
      ContDiffOn ℝ ∞ (fun y => (g y : ℂ)) V ∧
      (∀ y ∈ V, S y ∈ localBaseSet d t ∩ localBaseSet d s ∧
        T (b y) = S y ∧
        (g y : ℂ) = (frameTransition d t s (S y) 0 0 : ℂ) +
          (frameTransition d t s (S y) 1 0 : ℂ) * Complex.I ∧
        ∀ v : Model 2,
          normalCoordinates d t (S y) (normalVector d s (S y) v) =
            normalRotation (g y) v ∧
          normalCoordinates d s (S y) (normalVector d t (S y) v) =
            normalRotation (g y)⁻¹ v) ∧
      w = normalRotation (h x) z ∧
      z = normalRotation (h x)⁻¹ w ∧
      ‖w‖ = ‖z‖ ∧ (w = 0 ↔ z = 0) ∧
      (z ≠ 0 → h x = normalPhase w / normalPhase z ∧
        ∀ d : Circle, w = normalRotation d z → d = h x) ∧
      (∀ y ∈ V, h y ^ ν = g y) ∧
      (∀ y ∈ V, ((h y)⁻¹) ^ ν = (g y)⁻¹) ∧
      ContDiffOn ℝ ∞ (fun y => (h y : ℂ)) V ∧
      ContDiffOn ℝ ∞ (fun y => (((h y)⁻¹ : Circle) : ℂ)) V ∧
      ContDiffOn ℝ ∞
        (fun p : Model 2 × Model 2 => normalRotation (h p.1) p.2)
        (V ×ˢ (univ : Set (Model 2))) ∧
      ContDiffOn ℝ ∞
        (fun p : Model 2 × Model 2 => normalRotation (h p.1)⁻¹ p.2)
        (V ×ˢ (univ : Set (Model 2))) ∧
      (∀ y ∈ V, ∀ v : Model 2,
        coverMap ν (normalRotation (h y) v) =
          normalRotation (g y) (coverMap ν v) ∧
        coverMap ν (normalRotation (h y)⁻¹ v) =
          normalRotation (g y)⁻¹ (coverMap ν v)) ∧
      (∀ y ∈ V, ∀ v : Model 2, v ≠ 0 →
        normalRotation (h y) v ≠ 0 ∧ normalRotation (h y)⁻¹ v ≠ 0 ∧
        normalPhase (normalRotation (h y) v) = h y * normalPhase v ∧
        normalPhase (normalRotation (h y)⁻¹ v) = (h y)⁻¹ * normalPhase v) ∧
      (∀ y ∈ V, ∀ v : Model 2,
        normalRotation (h y)⁻¹ (normalRotation (h y) v) = v ∧
        normalRotation (h y) (normalRotation (h y)⁻¹ v) = v ∧
        ‖normalRotation (h y) v‖ = ‖v‖ ∧
        ‖normalRotation (h y)⁻¹ v‖ = ‖v‖) ∧
      (∀ y ∈ V, ∀ (d : Circle) (v : Model 2),
        normalRotation (h y) (normalRotation d v) =
          normalRotation d (normalRotation (h y) v) ∧
        normalRotation (h y)⁻¹ (normalRotation d v) =
          normalRotation d (normalRotation (h y)⁻¹ v)) ∧
      (∀ ell : ℕ,
        (∀ i j : Fin 2, ContDiffOn ℝ ∞
          (fun y => (deckGauge ell (h y) : Matrix2) i j) V) ∧
        (∀ i j : Fin 2, ContDiffOn ℝ ∞
          (fun y => (deckGauge ell ((h y)⁻¹) : Matrix2) i j) V) ∧
        ∀ y ∈ V,
          (deckGauge ell (h y) : Matrix2) =
            !![((h y : ℂ) ^ ell)⁻¹, 0; 0, (h y : ℂ) ^ ell] ∧
          (deckGauge ell ((h y)⁻¹) : Matrix2) =
            !![(h y : ℂ) ^ ell, 0; 0, ((h y : ℂ) ^ ell)⁻¹] ∧
          deckGauge ell ((h y)⁻¹) = (deckGauge ell (h y))⁻¹ ∧
          (∀ d : Circle, deckGauge ell (h y * d) =
            deckGauge ell (h y) * deckGauge ell d) ∧
          ∀ v : Model 2, v ≠ 0 →
            killingGauge ell (normalRotation (h y) v) =
              deckGauge ell (h y) * killingGauge ell v ∧
            killingGauge ell (normalRotation (h y)⁻¹ v) =
              deckGauge ell ((h y)⁻¹) * killingGauge ell v ∧
            (deckGauge ell (h y) : Matrix2) 0 0 *
                ((normalPhase v : ℂ) ^ ell)⁻¹ =
              ((normalPhase (normalRotation (h y) v) : ℂ) ^ ell)⁻¹ ∧
            (deckGauge ell (h y) : Matrix2) 1 1 *
                (normalPhase v : ℂ) ^ ell =
              (normalPhase (normalRotation (h y) v) : ℂ) ^ ell) ∧
    ∃ e : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2),
      e.source = V ×ˢ (univ : Set (Model 2)) ∧
      e.target = (b.target ∩ b.symm ⁻¹' V) ×ˢ (univ : Set (Model 2)) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p, e p = (b p.1, normalRotation (h p.1) p.2)) ∧
      (∀ p, e.symm p =
        (b.symm p.1, normalRotation (h (b.symm p.1))⁻¹ p.2)) ∧
      (x, z) ∈ e.source ∧ (b x, w) ∈ e.target ∧
      e (x, z) = (b x, w) ∧ e.symm (b x, w) = (x, z) ∧
      (∀ y ∈ V, e (y, 0) = (b y, 0) ∧ e.symm (b y, 0) = (y, 0)) ∧
      (∀ p ∈ e.source, ‖(e p).2‖ = ‖p.2‖ ∧ ((e p).2 = 0 ↔ p.2 = 0)) ∧
      (∀ p ∈ e.target, ‖(e.symm p).2‖ = ‖p.2‖ ∧ ((e.symm p).2 = 0 ↔ p.2 = 0)) ∧
      (∀ p ∈ e.source,
        T (e p).1 = S p.1 ∧
        coverMap ν (e p).2 =
          normalCoordinates d t (S p.1) (normalVector d s (S p.1) (coverMap ν p.2)) ∧
        normalVector d t (S p.1) (coverMap ν (e p).2) =
          normalVector d s (S p.1) (coverMap ν p.2)) ∧
      (∀ p ∈ e.target,
        S (e.symm p).1 = T p.1 ∧
        coverMap ν (e.symm p).2 =
          normalCoordinates d s (T p.1) (normalVector d t (T p.1) (coverMap ν p.2)) ∧
        normalVector d s (T p.1) (coverMap ν (e.symm p).2) =
          normalVector d t (T p.1) (coverMap ν p.2)) ∧
      ∀ A B : Model 2 × Model 2 → Model 4,
        (∀ y ∈ V, ∀ u : Model 2,
          B (b y, normalCoordinates d t (S y) (normalVector d s (S y) u)) = A (y, u)) →
        (∀ p ∈ e.source, B ((e p).1, coverMap ν (e p).2) =
          A (p.1, coverMap ν p.2)) ∧
        (∀ p ∈ e.target, A ((e.symm p).1, coverMap ν (e.symm p).2) =
          B (p.1, coverMap ν p.2)) := by
  intro K d _G s t x hx hp S T b ν hν z w hw
  refine Exists.elim
    (actualNormalFramesGiveSmoothBaseAndCircleChanges d s t x hx hp) ?_
  intro g hbase
  have hxb := hbase.1
  have hb := hbase.2.2.2.2.1
  have hbi := hbase.2.2.2.2.2.1
  have hg := hbase.2.2.2.2.2.2.1
  have hframe := hbase.2.2.2.2.2.2.2.2.2.2.1
  have hreverse := hbase.2.2.2.2.2.2.2.2.2.2.2
  have hmatch : coverMap ν w = normalRotation (g x) (coverMap ν z) :=
    hw.trans ((hframe x hxb).2.2.2 (coverMap ν z)).1
  refine Exists.elim
    (matchingNormalLiftsGiveSmoothChartTransitions ν hν b.source b.open_source
      x hxb g hg z w hmatch) ?_
  intro V hbranch
  refine Exists.elim hbranch ?_
  intro h hlocal
  have hV := hlocal.1
  have hxV := hlocal.2.1
  have hsub := hlocal.2.2.1
  have hfw := hlocal.2.2.2.1
  have htail := hlocal.2.2.2
  have hroot := htail.2.2.2.2.2
  have hf := hroot.2.2.2.2.1
  have hi := hroot.2.2.2.2.2.1
  have hcov := hroot.2.2.2.2.2.2.1
  refine Exists.intro g (Exists.intro V (Exists.intro h ?_))
  refine ⟨hV, hxV, hsub, hb, hbi, hg.mono hsub, ?_, ?_⟩
  · intro y hy
    have hfr := hframe y (hsub hy)
    refine ⟨hfr.1, hfr.2.1, hfr.2.2.1, ?_⟩
    intro v
    have hv := hfr.2.2.2 v
    exact ⟨hv.1, hv.2.1⟩
  refine replaceLocalTail htail ?_
  refine Exists.elim (productChange b V h x z w hb hbi hV hxV hsub hfw hf hi) ?_
  intro e hprod
  refine Exists.intro e (extendProduct hprod ?_)
  have hsrc := hprod.1
  have htgt := hprod.2.1
  have he := hprod.2.2.2.2.1
  have hei := hprod.2.2.2.2.2.1
  have hs (p : Model 2 × Model 2) (hp' : p ∈ e.source) : p.1 ∈ V :=
    (show p ∈ V ×ˢ (univ : Set (Model 2)) from hsrc ▸ hp').1
  have ht (p : Model 2 × Model 2) (hp' : p ∈ e.target) :
      p.1 ∈ b.target ∧ b.symm p.1 ∈ V :=
    (show p ∈ (b.target ∩ b.symm ⁻¹' V) ×ˢ (univ : Set (Model 2))
      from htgt ▸ hp').1
  have hforward (p : Model 2 × Model 2) (hp' : p ∈ e.source) :
      T (e p).1 = S p.1 ∧
      coverMap ν (e p).2 =
        normalCoordinates d t (S p.1) (normalVector d s (S p.1) (coverMap ν p.2)) ∧
      normalVector d t (S p.1) (coverMap ν (e p).2) =
        normalVector d s (S p.1) (coverMap ν p.2) := by
    have hy := hs p hp'
    have hfr := hframe p.1 (hsub hy)
    have hvec := hfr.2.2.2 (coverMap ν p.2)
    have hc : coverMap ν (e p).2 = normalRotation (g p.1) (coverMap ν p.2) := by
      rw [he p]
      exact (hcov p.1 hy p.2).1
    have hfst : (e p).1 = b p.1 := congrArg Prod.fst (he p)
    have hbaseEq : T (e p).1 = S p.1 := (congrArg T hfst).trans hfr.2.1
    exact ⟨hbaseEq, fiberIdentity d s t (S p.1) hfr.1.1 (coverMap ν p.2)
      (coverMap ν (e p).2) (g p.1) hc hvec.1⟩
  have hbackward (p : Model 2 × Model 2) (hp' : p ∈ e.target) :
      S (e.symm p).1 = T p.1 ∧
      coverMap ν (e.symm p).2 =
        normalCoordinates d s (T p.1) (normalVector d t (T p.1) (coverMap ν p.2)) ∧
      normalVector d s (T p.1) (coverMap ν (e.symm p).2) =
        normalVector d t (T p.1) (coverMap ν p.2) := by
    have hz' := ht p hp'
    have hfr := hreverse p.1 hz'.1
    have hc : coverMap ν (e.symm p).2 =
        normalRotation (g (b.symm p.1))⁻¹ (coverMap ν p.2) := by
      rw [hei p]
      exact (hcov (b.symm p.1) hz'.2 p.2).2
    have hfst : (e.symm p).1 = b.symm p.1 := congrArg Prod.fst (hei p)
    have hbaseEq : S (e.symm p).1 = T p.1 := (congrArg S hfst).trans hfr.2.1
    exact ⟨hbaseEq, fiberIdentity d t s (T p.1) hfr.1.1 (coverMap ν p.2)
      (coverMap ν (e.symm p).2) (g (b.symm p.1))⁻¹ hc (hfr.2.2 (coverMap ν p.2))⟩
  exact ⟨hforward, hbackward, physicalChange ν V b
    (fun y u => normalCoordinates d t (S y) (normalVector d s (S y) u)) e hs
    (fun p => congrArg Prod.fst (he p)) (fun p hy => (hforward p hy).2.1)⟩

end KnotHolonomy.ProofExecution20261113.OriginalMatchingLiftsGiveActualSmoothProductChartChanges
