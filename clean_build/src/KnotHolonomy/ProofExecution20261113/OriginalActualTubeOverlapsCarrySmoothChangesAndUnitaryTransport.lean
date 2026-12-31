import KnotHolonomy.ProofExecution20261113.OriginalEqualUniformizingPointsDetermineBothNormalCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalMatchingLiftsGiveActualSmoothProductChartChanges
import KnotHolonomy.ProofExecution20261113.OriginalFourCoordinateChangesTransportTheCorrectedUnitaryFrames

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
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame
open KnotHolonomy.Dots.Development.SingularAnalysis
open CompatibleCover NormalCone
open ASDAdjoint
open OriginalEqualUniformizingPointsDetermineBothNormalCoordinates
open OriginalMatchingLiftsGiveActualSmoothProductChartChanges
open OriginalFourCoordinateChangesTransportTheCorrectedUnitaryFrames

open private composeUnitary from
  KnotHolonomy.ProofExecution20261113.OriginalFourCoordinateChangesTransportTheCorrectedUnitaryFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalActualTubeOverlapsCarrySmoothChangesAndUnitaryTransport

universe u

/-- The same family also operates in the reverse transition. Its value at
the inverse phase is the inverse isometry, as follows from the two rows. -/
private theorem inverseAction
    (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hU : ∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1)
    (c : Circle) (v : SU2Model) :
    (U c).symm v = U c⁻¹ v := by
  have hunit : U 1 v = v := by
    ext i
    fin_cases i
    · change U 1 v 0 = v 0
      rw [(hU _ _).1, one_pow, inv_one, Circle.coe_one, one_mul]
    · change U 1 v 1 = v 1
      rw [(hU _ _).2, one_pow, Circle.coe_one, one_mul]
  apply (U c).injective
  rw [(U c).apply_symm_apply, ← composeUnitary ell U hU, mul_inv_cancel, hunit]

/-- On the target the inverse phase has a smooth complex representative.
This also applies at points where the ordinary off-axis phase is undefined. -/
private theorem smoothInversePhase
    (W : Set (Model 4)) (h : Model 4 → Circle)
    (hh : ContDiffOn ℝ ∞ (fun z => (h z : ℂ)) W) :
    ContDiffOn ℝ ∞ (fun z => (((h z)⁻¹ : Circle) : ℂ)) W := by
  apply (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hh).congr
  intro z _
  exact Circle.coe_inv_eq_conj (h z)

/-- The two real charts in a tube determine a genuine smooth change at every
pair of lifts of the same point. Keep the smooth phase on the whole source,
including the axis. Its restriction to the complement supplies transport
for each pair of corrected frames, with either direction of base transport. -/
theorem actualTubeOverlapsCarrySmoothChangesAndUnitaryTransport :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (W : Completion.Surface d → Set (Model 2))
    (D' : Completion.Surface d → ASDGeometry.AdaptedNormalChart G),
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ a, W a ⊆ (surfaceChart d a).source) →
    (∀ a, (D' a).chart.target ⊆ T.target ∧
      ∀ t ∈ (D' a).chart.source,
        ASDGeometry.baseCoordinates t ∈ W a ∧
        let p := surfaceChart d a (ASDGeometry.baseCoordinates t)
        T.symm ((D' a).chart t) = ⟨p, normalVector d a p (ASDGeometry.normalProjection t)⟩) →
    ∀ (ν : ℕ), 0 < ν →
    ∀ (i j : Completion.Surface d) (z w : Model 4),
    let C := D' i
    let C' := D' j
    z ∈ ASDGeometry.uniformizingSource G ν C →
    w ∈ ASDGeometry.uniformizingSource G ν C' →
    ASDGeometry.uniformizingMap G ν C' w = ASDGeometry.uniformizingMap G ν C z →
    let blocks := fun t : Model 4 =>
      (ASDGeometry.baseCoordinates t, ASDGeometry.normalProjection t)
    ∃ (V : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2))
      (h : Model 2 → Circle) (D : OpenPartialHomeomorph (Model 4) (Model 4)),
      ContDiffOn ℝ ∞ V V.source ∧ ContDiffOn ℝ ∞ V.symm V.target ∧
      blocks z ∈ V.source ∧ V (blocks z) = blocks w ∧
      ContDiffOn ℝ ∞ (fun p : Model 2 × Model 2 => (h p.1 : ℂ)) V.source ∧
      (∀ p ∈ V.source,
        (V p).2 = normalRotation (h p.1) p.2 ∧
        surfaceChart d j (V p).1 = surfaceChart d i p.1 ∧
        let q := surfaceChart d i p.1
        normalVector d j q (coverMap ν (V p).2) =
          normalVector d i q (coverMap ν p.2)) ∧
      (∀ p ∈ V.target,
        let pack := fun x v : Model 2 =>
          (WithLp.toLp 2 ![x 0, x 1, v 0, v 1] : Model 4)
        let A := pack (V.symm p).1 (coverMap ν (V.symm p).2)
        let B := pack p.1 (coverMap ν p.2)
        A ∈ C.chart.source → B ∈ C'.chart.source → C.chart A = C'.chart B) ∧
      z ∈ D.source ∧ D z = w ∧ w ∈ D.target ∧ D.symm w = z ∧
      D.source ⊆ ASDGeometry.uniformizingSource G ν C ∧
      D.target ⊆ ASDGeometry.uniformizingSource G ν C' ∧
      ContDiffOn ℝ ∞ D D.source ∧ ContDiffOn ℝ ∞ D.symm D.target ∧
      (∀ t ∈ D.source,
        ASDGeometry.uniformizingMap G ν C' (D t) = ASDGeometry.uniformizingMap G ν C t) ∧
      (∀ t ∈ D.target,
        ASDGeometry.uniformizingMap G ν C (D.symm t) = ASDGeometry.uniformizingMap G ν C' t) ∧
      (∀ t ∈ D.source,
        let x := ASDGeometry.baseCoordinates t
        let y := ASDGeometry.baseCoordinates (D t)
        let p := surfaceChart d i x
        let q := surfaceChart d j y
        x ∈ W i ∧ y ∈ W j ∧ q = p ∧
        p ∈ localBaseSet d j ∩ localBaseSet d i ∧
        y = (surfaceChart d j).symm p ∧ x = (surfaceChart d i).symm q ∧
        T.symm (ASDGeometry.uniformizingMap G ν C' (D t)) =
          ⟨p, normalVector d i p (coverMap ν (ASDGeometry.normalProjection t))⟩ ∧
        T.symm (ASDGeometry.uniformizingMap G ν C t) =
          ⟨q, normalVector d j q (coverMap ν (ASDGeometry.normalProjection (D t)))⟩) ∧
      (∀ t ∈ D.target,
        surfaceChart d i (ASDGeometry.baseCoordinates (D.symm t)) =
          surfaceChart d j (ASDGeometry.baseCoordinates t)) ∧
      let a := fun t : Model 4 => h (ASDGeometry.baseCoordinates t)
      let θ := fun t : Model 4 => normalPhase (ASDGeometry.normalProjection t)
      ContDiffOn ℝ ∞ (fun t => (a t : ℂ)) D.source ∧
      ContDiffOn ℝ ∞ (fun t => (a (D.symm t) : ℂ)) D.target ∧
      ContDiffOn ℝ ∞ (fun t => (((a (D.symm t))⁻¹ : Circle) : ℂ)) D.target ∧
      (∀ t ∈ D.source,
        blocks t ∈ V.source ∧ blocks (D t) = V (blocks t) ∧
        ASDGeometry.normalProjection (D t) =
          normalRotation (a t) (ASDGeometry.normalProjection t) ∧
        ASDGeometry.normalRadius (D t) = ASDGeometry.normalRadius t ∧
        (D t ∈ OffAxisSource (G := G) ν C' ↔ t ∈ OffAxisSource (G := G) ν C) ∧
        (t ∈ OffAxisSource (G := G) ν C →
          θ (D t) = a t * θ t ∧ θ (D t) / θ t = a t)) ∧
      (∀ t ∈ D.target, t ∈ OffAxisSource (G := G) ν C' →
        D.symm t ∈ OffAxisSource (G := G) ν C ∧
        θ (D.symm t) = (a (D.symm t))⁻¹ * θ t) ∧
      (∃ R : OpenPartialHomeomorph (Model 4) (Model 4),
        R.source = D.source ∩ OffAxisSource (G := G) ν C ∧
        R.target = D.target ∩ OffAxisSource (G := G) ν C' ∧
        (∀ t, R t = D t) ∧ (∀ t, R.symm t = D.symm t) ∧
        ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target) ∧
      (∀ (E : FramedSU2Bundle.{u} d G) (ell : ℕ)
        (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
        (F₀ : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
        (∀ (c : Circle) (v : SU2Model),
          U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
          U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
        ∀ (L : ∀ s : OffAxisSource (G := G) ν C,
            E.Fiber (coverPoint ν C s) ≃ₗᵢ[ℂ] SU2Model)
          (H : ∀ t : OffAxisSource (G := G) ν C',
            E.Fiber (coverPoint ν C' t) ≃ₗᵢ[ℂ] SU2Model),
          (∀ s, L s = (F₀ (coverPoint ν C s)).trans (U (θ s.val))) →
          (∀ t, H t = (F₀ (coverPoint ν C' t)).trans (U (θ t.val))) →
          (∀ (s : OffAxisSource (G := G) ν C) (t : OffAxisSource (G := G) ν C'),
            s.val ∈ D.source → t.val = D s.val →
            ∀ (hbase : coverPoint ν C' t = coverPoint ν C s)
              (v : E.Fiber (coverPoint ν C s)),
              H t (hbase.symm ▸ v) = U (a s.val) (L s v)) ∧
          ∀ (t : OffAxisSource (G := G) ν C') (s : OffAxisSource (G := G) ν C),
            t.val ∈ D.target → s.val = D.symm t.val →
            ∀ (hbase : coverPoint ν C s = coverPoint ν C' t)
              (v : E.Fiber (coverPoint ν C' t)),
              L s (hbase.symm ▸ v) = U (a (D.symm t.val))⁻¹ (H t v)) ∧
      ∀ (s : OffAxisSource (G := G) ν C) (t : OffAxisSource (G := G) ν C'),
        s.val ∈ D.source → t.val = D s.val →
        coverPoint ν C' t = coverPoint ν C s ∧
        θ t.val = a s.val * θ s.val ∧
        θ t.val / θ s.val = a s.val ∧
        ∀ (E : FramedSU2Bundle.{u} d G) (ell : ℕ)
          (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
          (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
          (∀ (c : Circle) (v : SU2Model),
            U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
            U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
          ∀ (L : E.Fiber (coverPoint ν C s) ≃ₗᵢ[ℂ] SU2Model)
            (H : E.Fiber (coverPoint ν C' t) ≃ₗᵢ[ℂ] SU2Model),
            L = (F (coverPoint ν C s)).trans (U (θ s.val)) →
            H = (F (coverPoint ν C' t)).trans (U (θ t.val)) →
            ∀ hbase : coverPoint ν C' t = coverPoint ν C s,
              (∀ v : E.Fiber (coverPoint ν C s),
                H (hbase.symm ▸ v) = U (a s.val) (L v)) ∧
              (∀ v : SU2Model,
                H.symm v = (hbase.symm ▸ L.symm ((U (a s.val)).symm v))) ∧
              (∀ v : E.Fiber (coverPoint ν C' t),
                L (hbase ▸ v) = (U (a s.val)).symm (H v)) ∧
              (∀ v : SU2Model,
                L.symm v = (hbase ▸ H.symm (U (a s.val) v))) ∧
              (∀ v : SU2Model, H (hbase.symm ▸ L.symm v) = U (a s.val) v) ∧
              (∀ v : SU2Model, L (hbase ▸ H.symm v) = (U (a s.val)).symm v) ∧
              (∀ (T : SU2Model →L[ℂ] SU2Model) (v : SU2Model),
                H (hbase.symm ▸ L.symm (T (L (hbase ▸ H.symm v)))) =
                  U (a s.val) (T ((U (a s.val)).symm v))) ∧
              (∀ (T : SU2Model →L[ℂ] SU2Model) (v : SU2Model),
                L (hbase ▸ H.symm (T (H (hbase.symm ▸ L.symm v)))) =
                  (U (a s.val)).symm (T (U (a s.val) v))) := by
  intro K d G _
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  let _ := G.surfaceT2
  let _ := G.surfaceSecondCountable
  let _ := normalFiberBundle d
  let _ := normalVectorBundle d
  intro F T W D' hF hW hD ν hν i j z w C C' hz hw heq blocks
  let S := surfaceChart d i
  let R := surfaceChart d j
  let x := ASDGeometry.baseCoordinates z
  let y := ASDGeometry.baseCoordinates w
  let u := ASDGeometry.normalProjection z
  let v := ASDGeometry.normalProjection w
  have hcommon :=
    equalUniformizingPointsDetermineBothNormalCoordinates d F T W D' hF hW hD i j
  have hrotated := hcommon.2.2.1
  have hpair := hcommon.2.2.2
  have hactual := hpair ν z w hz hw
  have hx := hactual.2.2.1
  have hread := hactual.2.2.2.2.2 heq
  have hp := hread.1
  have hy := hread.2.2.1
  have hmatch : coverMap ν v =
      normalCoordinates d j (S x) (normalVector d i (S x) (coverMap ν u)) :=
    hread.2.2.2.2.1
  obtain ⟨_g, B, h, hlift⟩ :=
    matchingLiftsGiveActualSmoothProductChartChanges d i j x hx hp ν hν u v hmatch
  have hmoving := hlift.2.2.2.2.2.2.2
  have hsmooth := hmoving.2.2.2.2.2.2.2
  have hsm := hsmooth.1
  have hcov := hsmooth.2.2.2.2
  obtain ⟨V, hprod⟩ := hcov.2.2.2.2.2
  have hsrc := hprod.1
  have hse := hprod.2.2.1
  have hsi := hprod.2.2.2.1
  have he := hprod.2.2.2.2.1
  have hcenters := hprod.2.2.2.2.2.2
  have hex := hcenters.1
  have hew := hcenters.2.2.1
  have hforward := hcenters.2.2.2.2.2.2.2.1
  have hsz : blocks z ∈ V.source := hex
  have hzw : V (blocks z) = blocks w := by
    change V (x, u) = (y, v)
    have hfirst : y = (S.trans R.symm) x := hy
    exact hew.trans (congrArg (fun r => (r, v)) hfirst.symm)
  have hproj : MapsTo Prod.fst V.source B := by
    intro p hp'
    have hmem : p ∈ B ×ˢ (univ : Set (Model 2)) := hsrc ▸ hp'
    exact hmem.1
  have hh : ContDiffOn ℝ ∞
      (fun p : Model 2 × Model 2 => (h p.1 : ℂ)) V.source :=
    hsm.comp contDiff_fst.contDiffOn hproj
  have hrot (p : Model 2 × Model 2) (_hp : p ∈ V.source) :
      (V p).2 = normalRotation (h p.1) p.2 :=
    congrArg Prod.snd (he p)
  have hnormal (p : Model 2 × Model 2) (hp' : p ∈ V.source) :
      R (V p).1 = S p.1 ∧
      normalVector d j (S p.1) (coverMap ν (V p).2) =
        normalVector d i (S p.1) (coverMap ν p.2) := by
    have hv := hforward p hp'
    exact ⟨hv.1, hv.2.2⟩
  obtain ⟨hagree, hreverse⟩ := hrotated ν V h hrot hnormal
  obtain ⟨D, hzs, hdzw, hwt, hdwz, hsrcD, htgtD, hd, hdi, hbase, hback, hrest⟩ :=
    fourCoordinateChangesTransportTheCorrectedUnitaryFrames.{u} G ν C C' V h
      hse hsi hh hrot z w hz hw hsz hzw hagree
  refine ⟨V, h, D, hse, hsi, hsz, hzw, hh, ?_, hreverse,
    hzs, hdzw, hwt, hdwz, hsrcD, htgtD, hd, hdi, hbase, hback, ?_, ?_, ?_⟩
  · intro p hmem
    exact ⟨hrot p hmem, hnormal p hmem⟩
  · intro t ht x₀ y₀ p q
    obtain ⟨hx₀, hy₀, _, _, hiff, hread₀⟩ :=
      hpair ν t (D t) (hsrcD ht) (htgtD (D.map_source ht))
    have hq : q = p := (hiff.mp (hbase t ht)).1
    obtain ⟨hp₀, _, hyq, hxp, _, _, hleft, hright⟩ := hread₀ (hbase t ht)
    exact ⟨hx₀, hy₀, hq, hp₀, hyq, hxp, hleft, hright⟩
  · intro t ht
    obtain ⟨_, _, _, _, hiff, _⟩ :=
      hpair ν (D.symm t) t (hsrcD (D.map_target ht)) (htgtD ht)
    exact (hiff.mp (hback t ht).symm).1.symm
  intro a θ
  obtain ⟨ha, hai, hchange, hchangeInv, hrestrict, hgraph⟩ := hrest
  have hinvPhase := smoothInversePhase D.target (fun t => a (D.symm t)) hai
  refine ⟨ha, hai, hinvPhase, hchange, hchangeInv, hrestrict, ?_, hgraph⟩
  intro E ell U F₀ hU L H hL hH
  constructor
  · intro s t hs ht hbase' v₀
    have hm := (hgraph s t hs ht).2.2.2 E ell U F₀ hU
      (L s) (H t) (hL s) (hH t) hbase'
    exact hm.1 v₀
  · intro t s ht hs hbase' v₀
    have hmem : s.val ∈ D.source := by
      rw [hs]
      exact D.map_target ht
    have hval : t.val = D s.val := by
      rw [hs, D.right_inv ht]
    have hm := (hgraph s t hmem hval).2.2.2 E ell U F₀ hU
      (L s) (H t) (hL s) (hH t) hbase'.symm
    have hphase : a (D.symm t.val) = a s.val :=
      congrArg a hs.symm
    rw [hphase]
    exact (hm.2.2.1 v₀).trans (inverseAction ell U hU (a s.val) (H t v₀))

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞)
    (W : Completion.Surface d → Set (Model 2))
    (D' : Completion.Surface d → ASDGeometry.AdaptedNormalChart G),
    (∀ y ∈ T.target, F (T.symm y) = y) →
    (∀ a, W a ⊆ (surfaceChart d a).source) →
    (∀ a, (D' a).chart.target ⊆ T.target ∧
      ∀ t ∈ (D' a).chart.source,
        ASDGeometry.baseCoordinates t ∈ W a ∧
        let p := surfaceChart d a (ASDGeometry.baseCoordinates t)
        T.symm ((D' a).chart t) = ⟨p, normalVector d a p (ASDGeometry.normalProjection t)⟩) →
    ∀ (ν : ℕ), 0 < ν →
    ∀ (i j : Completion.Surface d) (z w : Model 4),
    let C := D' i
    let C' := D' j
    z ∈ ASDGeometry.uniformizingSource G ν C →
    w ∈ ASDGeometry.uniformizingSource G ν C' →
    ASDGeometry.uniformizingMap G ν C' w = ASDGeometry.uniformizingMap G ν C z →
    let blocks := fun t : Model 4 =>
      (ASDGeometry.baseCoordinates t, ASDGeometry.normalProjection t)
    ∃ (V : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2))
      (h : Model 2 → Circle) (D : OpenPartialHomeomorph (Model 4) (Model 4)),
      ContDiffOn ℝ ∞ V V.source ∧ ContDiffOn ℝ ∞ V.symm V.target ∧
      blocks z ∈ V.source ∧ V (blocks z) = blocks w ∧
      ContDiffOn ℝ ∞ (fun p : Model 2 × Model 2 => (h p.1 : ℂ)) V.source ∧
      (∀ p ∈ V.source,
        (V p).2 = normalRotation (h p.1) p.2 ∧
        surfaceChart d j (V p).1 = surfaceChart d i p.1 ∧
        let q := surfaceChart d i p.1
        normalVector d j q (coverMap ν (V p).2) =
          normalVector d i q (coverMap ν p.2)) ∧
      (∀ p ∈ V.target,
        let pack := fun x v : Model 2 =>
          (WithLp.toLp 2 ![x 0, x 1, v 0, v 1] : Model 4)
        let A := pack (V.symm p).1 (coverMap ν (V.symm p).2)
        let B := pack p.1 (coverMap ν p.2)
        A ∈ C.chart.source → B ∈ C'.chart.source → C.chart A = C'.chart B) ∧
      z ∈ D.source ∧ D z = w ∧ w ∈ D.target ∧ D.symm w = z ∧
      D.source ⊆ ASDGeometry.uniformizingSource G ν C ∧
      D.target ⊆ ASDGeometry.uniformizingSource G ν C' ∧
      ContDiffOn ℝ ∞ D D.source ∧ ContDiffOn ℝ ∞ D.symm D.target ∧
      (∀ t ∈ D.source,
        ASDGeometry.uniformizingMap G ν C' (D t) = ASDGeometry.uniformizingMap G ν C t) ∧
      (∀ t ∈ D.target,
        ASDGeometry.uniformizingMap G ν C (D.symm t) = ASDGeometry.uniformizingMap G ν C' t) ∧
      (∀ t ∈ D.source,
        let x := ASDGeometry.baseCoordinates t
        let y := ASDGeometry.baseCoordinates (D t)
        let p := surfaceChart d i x
        let q := surfaceChart d j y
        x ∈ W i ∧ y ∈ W j ∧ q = p ∧
        p ∈ localBaseSet d j ∩ localBaseSet d i ∧
        y = (surfaceChart d j).symm p ∧ x = (surfaceChart d i).symm q ∧
        T.symm (ASDGeometry.uniformizingMap G ν C' (D t)) =
          ⟨p, normalVector d i p (coverMap ν (ASDGeometry.normalProjection t))⟩ ∧
        T.symm (ASDGeometry.uniformizingMap G ν C t) =
          ⟨q, normalVector d j q (coverMap ν (ASDGeometry.normalProjection (D t)))⟩) ∧
      (∀ t ∈ D.target,
        surfaceChart d i (ASDGeometry.baseCoordinates (D.symm t)) =
          surfaceChart d j (ASDGeometry.baseCoordinates t)) ∧
      let a := fun t : Model 4 => h (ASDGeometry.baseCoordinates t)
      let θ := fun t : Model 4 => normalPhase (ASDGeometry.normalProjection t)
      ContDiffOn ℝ ∞ (fun t => (a t : ℂ)) D.source ∧
      ContDiffOn ℝ ∞ (fun t => (a (D.symm t) : ℂ)) D.target ∧
      ContDiffOn ℝ ∞ (fun t => (((a (D.symm t))⁻¹ : Circle) : ℂ)) D.target ∧
      (∀ t ∈ D.source,
        blocks t ∈ V.source ∧ blocks (D t) = V (blocks t) ∧
        ASDGeometry.normalProjection (D t) =
          normalRotation (a t) (ASDGeometry.normalProjection t) ∧
        ASDGeometry.normalRadius (D t) = ASDGeometry.normalRadius t ∧
        (D t ∈ OffAxisSource (G := G) ν C' ↔ t ∈ OffAxisSource (G := G) ν C) ∧
        (t ∈ OffAxisSource (G := G) ν C →
          θ (D t) = a t * θ t ∧ θ (D t) / θ t = a t)) ∧
      (∀ t ∈ D.target, t ∈ OffAxisSource (G := G) ν C' →
        D.symm t ∈ OffAxisSource (G := G) ν C ∧
        θ (D.symm t) = (a (D.symm t))⁻¹ * θ t) ∧
      (∃ R : OpenPartialHomeomorph (Model 4) (Model 4),
        R.source = D.source ∩ OffAxisSource (G := G) ν C ∧
        R.target = D.target ∩ OffAxisSource (G := G) ν C' ∧
        (∀ t, R t = D t) ∧ (∀ t, R.symm t = D.symm t) ∧
        ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target) ∧
      (∀ (E : FramedSU2Bundle.{u} d G) (ell : ℕ)
        (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
        (F₀ : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
        (∀ (c : Circle) (v : SU2Model),
          U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
          U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
        ∀ (L : ∀ s : OffAxisSource (G := G) ν C,
            E.Fiber (coverPoint ν C s) ≃ₗᵢ[ℂ] SU2Model)
          (H : ∀ t : OffAxisSource (G := G) ν C',
            E.Fiber (coverPoint ν C' t) ≃ₗᵢ[ℂ] SU2Model),
          (∀ s, L s = (F₀ (coverPoint ν C s)).trans (U (θ s.val))) →
          (∀ t, H t = (F₀ (coverPoint ν C' t)).trans (U (θ t.val))) →
          (∀ (s : OffAxisSource (G := G) ν C) (t : OffAxisSource (G := G) ν C'),
            s.val ∈ D.source → t.val = D s.val →
            ∀ (hbase : coverPoint ν C' t = coverPoint ν C s)
              (v : E.Fiber (coverPoint ν C s)),
              H t (hbase.symm ▸ v) = U (a s.val) (L s v)) ∧
          ∀ (t : OffAxisSource (G := G) ν C') (s : OffAxisSource (G := G) ν C),
            t.val ∈ D.target → s.val = D.symm t.val →
            ∀ (hbase : coverPoint ν C s = coverPoint ν C' t)
              (v : E.Fiber (coverPoint ν C' t)),
              L s (hbase.symm ▸ v) = U (a (D.symm t.val))⁻¹ (H t v)) ∧
      ∀ (s : OffAxisSource (G := G) ν C) (t : OffAxisSource (G := G) ν C'),
        s.val ∈ D.source → t.val = D s.val →
        coverPoint ν C' t = coverPoint ν C s ∧
        θ t.val = a s.val * θ s.val ∧
        θ t.val / θ s.val = a s.val ∧
        ∀ (E : FramedSU2Bundle.{u} d G) (ell : ℕ)
          (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
          (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
          (∀ (c : Circle) (v : SU2Model),
            U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
            U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
          ∀ (L : E.Fiber (coverPoint ν C s) ≃ₗᵢ[ℂ] SU2Model)
            (H : E.Fiber (coverPoint ν C' t) ≃ₗᵢ[ℂ] SU2Model),
            L = (F (coverPoint ν C s)).trans (U (θ s.val)) →
            H = (F (coverPoint ν C' t)).trans (U (θ t.val)) →
            ∀ hbase : coverPoint ν C' t = coverPoint ν C s,
              (∀ v : E.Fiber (coverPoint ν C s),
                H (hbase.symm ▸ v) = U (a s.val) (L v)) ∧
              (∀ v : SU2Model,
                H.symm v = (hbase.symm ▸ L.symm ((U (a s.val)).symm v))) ∧
              (∀ v : E.Fiber (coverPoint ν C' t),
                L (hbase ▸ v) = (U (a s.val)).symm (H v)) ∧
              (∀ v : SU2Model,
                L.symm v = (hbase ▸ H.symm (U (a s.val) v))) ∧
              (∀ v : SU2Model, H (hbase.symm ▸ L.symm v) = U (a s.val) v) ∧
              (∀ v : SU2Model, L (hbase ▸ H.symm v) = (U (a s.val)).symm v) ∧
              (∀ (T : SU2Model →L[ℂ] SU2Model) (v : SU2Model),
                H (hbase.symm ▸ L.symm (T (L (hbase ▸ H.symm v)))) =
                  U (a s.val) (T ((U (a s.val)).symm v))) ∧
              (∀ (T : SU2Model →L[ℂ] SU2Model) (v : SU2Model),
                L (hbase ▸ H.symm (T (H (hbase.symm ▸ L.symm v)))) =
                  (U (a s.val)).symm (T (U (a s.val) v))) := actualTubeOverlapsCarrySmoothChangesAndUnitaryTransport.{u}

end KnotHolonomy.ProofExecution20261113.OriginalActualTubeOverlapsCarrySmoothChangesAndUnitaryTransport
