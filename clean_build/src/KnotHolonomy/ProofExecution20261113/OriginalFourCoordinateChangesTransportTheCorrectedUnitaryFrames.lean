import KnotHolonomy.ProofExecution20261113.OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 42000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open CompatibleCover NormalCone
open ASDAdjoint
open OriginalSplitNormalChangesRestrictToSmoothFourCoordinateChanges

namespace KnotHolonomy.ProofExecution20261113.OriginalFourCoordinateChangesTransportTheCorrectedUnitaryFrames

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- The adapted chart detects the axis of the *covered* coordinates.
Preservation of the radius identifies this with the original axis,
without any condition on the order at this step. -/
private theorem detectComplement
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (t : Model 4) (ht : t ∈ ASDGeometry.uniformizingSource G ν C)
    (hpack : ASDGeometry.normalUniformizingCoordinates ν t =
      WithLp.toLp 2 ![ASDGeometry.baseCoordinates t 0, ASDGeometry.baseCoordinates t 1,
        coverMap ν (ASDGeometry.normalProjection t) 0,
        coverMap ν (ASDGeometry.normalProjection t) 1]) :
    t ∈ OffAxisSource (G := G) ν C ↔ ASDGeometry.normalProjection t ≠ 0 := by
  let v := coverMap ν (ASDGeometry.normalProjection t)
  have hv : (v 0 = 0 ∧ v 1 = 0) ↔ v = 0 := by
    constructor
    · rintro ⟨h₀, h₁⟩
      ext i
      fin_cases i
      · exact h₀
      · exact h₁
    · intro hz
      rw [hz]
      exact ⟨rfl, rfl⟩
  have hn : v = 0 ↔ ASDGeometry.normalProjection t = 0 := by
    have hnorm : ‖v‖ = ‖ASDGeometry.normalProjection t‖ := coverMap_norm ν _
    rw [← norm_eq_zero, hnorm, norm_eq_zero]
  have hs : ASDGeometry.uniformizingMap G ν C t ∈ range (Completion.surfaceMap d) ↔
      ASDGeometry.normalProjection t = 0 := by
    refine (C.surface_iff (ASDGeometry.normalUniformizingCoordinates ν t) ht).trans ?_
    rw [hpack]
    exact hv.trans hn
  exact ⟨fun hmem => mt hs.mpr hmem.2, fun hne => ⟨ht, mt hs.mp hne⟩⟩

/-- A restricted physical chart identity is enough. No equation is
imposed on the arbitrary values of either chart outside its source. -/
private theorem agreeOnCoveredPoints
    (ν : ℕ) (C C' : ASDGeometry.AdaptedNormalChart G)
    (s t : Model 4) (hs : s ∈ ASDGeometry.uniformizingSource G ν C)
    (ht : t ∈ ASDGeometry.uniformizingSource G ν C')
    (A B : Model 4)
    (hA : ASDGeometry.normalUniformizingCoordinates ν s = A)
    (hB : ASDGeometry.normalUniformizingCoordinates ν t = B)
    (h : A ∈ C.chart.source → B ∈ C'.chart.source → C'.chart B = C.chart A) :
    ASDGeometry.uniformizingMap G ν C' t = ASDGeometry.uniformizingMap G ν C s := by
  change ASDGeometry.normalUniformizingCoordinates ν s ∈ C.chart.source at hs
  change ASDGeometry.normalUniformizingCoordinates ν t ∈ C'.chart.source at ht
  change C'.chart (ASDGeometry.normalUniformizingCoordinates ν t) =
    C.chart (ASDGeometry.normalUniformizingCoordinates ν s)
  rw [hA] at hs
  rw [hB] at ht
  rw [hA, hB]
  exact h hs ht

/-- Compute the product rule on the two literal rows of the action.
The inverse exponent is on row zero throughout. -/
private theorem composeUnitary
    (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hU : ∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1)
    (a b : Circle) (v : SU2Model) :
    U (a * b) v = U a (U b v) := by
  ext i
  fin_cases i
  · change U (a * b) v 0 = U a (U b v) 0
    rw [(hU _ _).1, (hU a _).1, (hU b _).1,
      mul_pow, mul_inv, Circle.coe_mul, mul_assoc]
  · change U (a * b) v 1 = U a (U b v) 1
    rw [(hU _ _).2, (hU a _).2, (hU b _).2,
      mul_pow, Circle.coe_mul, mul_assoc]

/-- Transport is reduced at the common physical point before evaluating
either corrected frame. The inverse formula determines its action on
arbitrary model vectors, even when the base equality was supplied by
a different proof. -/
private theorem transportFrames
    (E : FramedSU2Bundle.{u} d G)
    (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hmul : ∀ (a b : Circle) (v : SU2Model), U (a * b) v = U a (U b v))
    (q r : ASDGeometry.Complement G) (hbase : r = q)
    (a b c : Circle) (hc : c = a * b)
    (L : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber r ≃ₗᵢ[ℂ] SU2Model)
    (hL : L = (F q).trans (U b)) (hH : H = (F r).trans (U c)) :
    (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U a (L v)) ∧
    (∀ v : SU2Model, H.symm v = (hbase.symm ▸ L.symm ((U a).symm v))) ∧
    (∀ v : E.Fiber r, L (hbase ▸ v) = (U a).symm (H v)) ∧
    (∀ v : SU2Model, L.symm v = (hbase ▸ H.symm (U a v))) ∧
    (∀ v : SU2Model, H (hbase.symm ▸ L.symm v) = U a v) ∧
    (∀ v : SU2Model, L (hbase ▸ H.symm v) = (U a).symm v) ∧
    (∀ (T : SU2Model →L[ℂ] SU2Model) (v : SU2Model),
      H (hbase.symm ▸ L.symm (T (L (hbase ▸ H.symm v)))) =
        U a (T ((U a).symm v))) ∧
    (∀ (T : SU2Model →L[ℂ] SU2Model) (v : SU2Model),
      L (hbase ▸ H.symm (T (H (hbase.symm ▸ L.symm v)))) =
        (U a).symm (T (U a v))) := by
  subst r
  have he (v : E.Fiber q) : H v = U a (L v) := by
    rw [hL, hH, hc]
    exact hmul a b (F q v)
  have forward (v : SU2Model) : H (L.symm v) = U a v := by
    rw [he, L.apply_symm_apply]
  have reverseMap (v : SU2Model) : L (H.symm v) = (U a).symm v := by
    apply (U a).injective
    rw [← he, H.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨he, ?_, ?_, ?_, forward, reverseMap, ?_, ?_⟩
  · intro v
    change H.symm v = L.symm ((U a).symm v)
    apply H.injective
    rw [H.apply_symm_apply, he, L.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  · intro v
    change L v = (U a).symm (H v)
    rw [he, LinearIsometryEquiv.symm_apply_apply]
  · intro v
    change L.symm v = H.symm (U a v)
    apply H.injective
    rw [he, L.apply_symm_apply, H.apply_symm_apply]
  · intro T v
    change H (L.symm (T (L (H.symm v)))) = U a (T ((U a).symm v))
    rw [forward, reverseMap]
  · intro T v
    change L (H.symm (T (H (L.symm v)))) = (U a).symm (T (U a v))
    rw [reverseMap, forward]

theorem fourCoordinateChangesTransportTheCorrectedUnitaryFrames :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν : ℕ) (C C' : ASDGeometry.AdaptedNormalChart G)
    (V : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2))
    (h : Model 2 → Circle),
    ContDiffOn ℝ ∞ V V.source →
    ContDiffOn ℝ ∞ V.symm V.target →
    ContDiffOn ℝ ∞ (fun p : Model 2 × Model 2 => (h p.1 : ℂ)) V.source →
    (∀ p ∈ V.source, (V p).2 = normalRotation (h p.1) p.2) →
    ∀ z w : Model 4, z ∈ ASDGeometry.uniformizingSource G ν C →
    w ∈ ASDGeometry.uniformizingSource G ν C' →
    let blocks := fun t : Model 4 =>
      (ASDGeometry.baseCoordinates t, ASDGeometry.normalProjection t)
    let pack := fun x v : Model 2 =>
      (WithLp.toLp 2 ![x 0, x 1, v 0, v 1] : Model 4)
    blocks z ∈ V.source → V (blocks z) = blocks w →
    (∀ p ∈ V.source,
      let A := pack p.1 (coverMap ν p.2)
      let B := pack (V p).1 (normalRotation (h p.1 ^ ν) (coverMap ν p.2))
      A ∈ C.chart.source → B ∈ C'.chart.source → C'.chart B = C.chart A) →
    ∃ D : OpenPartialHomeomorph (Model 4) (Model 4),
      z ∈ D.source ∧ D z = w ∧ w ∈ D.target ∧ D.symm w = z ∧
      D.source ⊆ ASDGeometry.uniformizingSource G ν C ∧
      D.target ⊆ ASDGeometry.uniformizingSource G ν C' ∧
      ContDiffOn ℝ ∞ D D.source ∧ ContDiffOn ℝ ∞ D.symm D.target ∧
      (∀ t ∈ D.source,
        ASDGeometry.uniformizingMap G ν C' (D t) = ASDGeometry.uniformizingMap G ν C t) ∧
      (∀ t ∈ D.target,
        ASDGeometry.uniformizingMap G ν C (D.symm t) = ASDGeometry.uniformizingMap G ν C' t) ∧
      let a := fun t : Model 4 => h (ASDGeometry.baseCoordinates t)
      let θ := fun t : Model 4 => normalPhase (ASDGeometry.normalProjection t)
      ContDiffOn ℝ ∞ (fun t => (a t : ℂ)) D.source ∧
      ContDiffOn ℝ ∞ (fun t => (a (D.symm t) : ℂ)) D.target ∧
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
  intro K d G ν C C' V h hV hi hh hrot z w hz hw blocks pack hsz hzw hagree
  obtain ⟨D, hzs, hdzw, hwt, hdwz, hsrc, htgt, hd, hdi, hrest⟩ :=
    splitNormalChangesRestrictToSmoothFourCoordinateChanges ν V h hV hi hh hrot
      (ASDGeometry.uniformizingSource G ν C) (ASDGeometry.uniformizingSource G ν C')
      (ASDGeometry.uniformizingSource_isOpen G ν C)
      (ASDGeometry.uniformizingSource_isOpen G ν C') z w hz hw hsz hzw
  obtain ⟨ha, hai, hs, _ht, hf, _hb, hnormal, _hinverse, hpunctured, hcovered⟩ := hrest
  obtain ⟨hp, hpD, _hpInv⟩ := hcovered
  have hbase (s : Model 4) (hmem : s ∈ D.source) :
      ASDGeometry.uniformizingMap G ν C' (D s) = ASDGeometry.uniformizingMap G ν C s :=
    agreeOnCoveredPoints ν C C' s (D s) (hsrc hmem) (htgt (D.map_source hmem))
      _ _ (hp s) (hpD s hmem) (hagree (blocks s) ((hs s).mp hmem).1)
  have hbaseInv (t : Model 4) (hmem : t ∈ D.target) :
      ASDGeometry.uniformizingMap G ν C (D.symm t) = ASDGeometry.uniformizingMap G ν C' t := by
    have he := (hbase (D.symm t) (D.map_target hmem)).symm
    rw [D.right_inv hmem] at he
    exact he
  have hsource (s : Model 4) (hmem : s ∈ D.source) :
      s ∈ OffAxisSource (G := G) ν C ↔ ASDGeometry.normalProjection s ≠ 0 :=
    detectComplement ν C s (hsrc hmem) (hp s)
  have htarget (t : Model 4) (hmem : t ∈ D.target) :
      t ∈ OffAxisSource (G := G) ν C' ↔ ASDGeometry.normalProjection t ≠ 0 :=
    detectComplement ν C' t (htgt hmem) (hp t)
  refine ⟨D, hzs, hdzw, hwt, hdwz, hsrc, htgt, hd, hdi, hbase, hbaseInv, ?_⟩
  intro a θ
  have hoff (s : Model 4) (hmem : s ∈ D.source) :
      D s ∈ OffAxisSource (G := G) ν C' ↔ s ∈ OffAxisSource (G := G) ν C := by
    rw [htarget _ (D.map_source hmem), hsource _ hmem]
    exact (hnormal s hmem).2.2.2.2.2.1
  have hphase (s : Model 4) (hmem : s ∈ D.source)
      (hoff' : s ∈ OffAxisSource (G := G) ν C) :
      θ (D s) = a s * θ s ∧ θ (D s) / θ s = a s := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hlast⟩ := hnormal s hmem
    exact hlast ((hsource s hmem).mp hoff')
  refine ⟨ha, hai, ?_, ?_, ?_, ?_⟩
  · intro s hmem
    obtain ⟨_, hn, _, hr, _⟩ := hnormal s hmem
    exact ⟨((hs s).mp hmem).1, hf s, hn, hr, hoff s hmem, hphase s hmem⟩
  · intro t hmem ht
    have hs' := D.map_target hmem
    have hpt : D.symm t ∈ OffAxisSource (G := G) ν C := by
      apply (hoff (D.symm t) hs').mp
      rw [D.right_inv hmem]
      exact ht
    have he := (hphase (D.symm t) hs' hpt).1
    rw [D.right_inv hmem] at he
    exact ⟨hpt, by rw [he, inv_mul_cancel_left]⟩
  · obtain ⟨R, hrs, hrt, hr, hri, hdr, hdri⟩ := hpunctured
    refine ⟨R, ?_, ?_, hr, hri, hdr, hdri⟩
    · rw [hrs]
      ext s
      exact ⟨fun hmem => ⟨hmem.1, (hsource s hmem.1).mpr hmem.2⟩,
        fun hmem => ⟨hmem.1, (hsource s hmem.1).mp hmem.2⟩⟩
    · rw [hrt]
      ext t
      exact ⟨fun hmem => ⟨hmem.1, (htarget t hmem.1).mpr hmem.2⟩,
        fun hmem => ⟨hmem.1, (htarget t hmem.1).mp hmem.2⟩⟩
  · intro s t hmem he
    have hq : coverPoint ν C' t = coverPoint ν C s := by
      apply Subtype.ext
      change ASDGeometry.uniformizingMap G ν C' t.val = ASDGeometry.uniformizingMap G ν C s.val
      rw [he, hbase s.val hmem]
    have hp' : θ t.val = a s.val * θ s.val ∧ θ t.val / θ s.val = a s.val := by
      rw [he]
      exact hphase s.val hmem s.property
    refine ⟨hq, hp'.1, hp'.2, ?_⟩
    intro E ell U F hU L H hL hH hbase'
    exact transportFrames E F U (composeUnitary ell U hU)
      (coverPoint ν C s) (coverPoint ν C' t) hbase'
      (a s.val) (θ s.val) (θ t.val) hp'.1 L H hL hH

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν : ℕ) (C C' : ASDGeometry.AdaptedNormalChart G)
    (V : OpenPartialHomeomorph (Model 2 × Model 2) (Model 2 × Model 2))
    (h : Model 2 → Circle),
    ContDiffOn ℝ ∞ V V.source →
    ContDiffOn ℝ ∞ V.symm V.target →
    ContDiffOn ℝ ∞ (fun p : Model 2 × Model 2 => (h p.1 : ℂ)) V.source →
    (∀ p ∈ V.source, (V p).2 = normalRotation (h p.1) p.2) →
    ∀ z w : Model 4, z ∈ ASDGeometry.uniformizingSource G ν C →
    w ∈ ASDGeometry.uniformizingSource G ν C' →
    let blocks := fun t : Model 4 =>
      (ASDGeometry.baseCoordinates t, ASDGeometry.normalProjection t)
    let pack := fun x v : Model 2 =>
      (WithLp.toLp 2 ![x 0, x 1, v 0, v 1] : Model 4)
    blocks z ∈ V.source → V (blocks z) = blocks w →
    (∀ p ∈ V.source,
      let A := pack p.1 (coverMap ν p.2)
      let B := pack (V p).1 (normalRotation (h p.1 ^ ν) (coverMap ν p.2))
      A ∈ C.chart.source → B ∈ C'.chart.source → C'.chart B = C.chart A) →
    ∃ D : OpenPartialHomeomorph (Model 4) (Model 4),
      z ∈ D.source ∧ D z = w ∧ w ∈ D.target ∧ D.symm w = z ∧
      D.source ⊆ ASDGeometry.uniformizingSource G ν C ∧
      D.target ⊆ ASDGeometry.uniformizingSource G ν C' ∧
      ContDiffOn ℝ ∞ D D.source ∧ ContDiffOn ℝ ∞ D.symm D.target ∧
      (∀ t ∈ D.source,
        ASDGeometry.uniformizingMap G ν C' (D t) = ASDGeometry.uniformizingMap G ν C t) ∧
      (∀ t ∈ D.target,
        ASDGeometry.uniformizingMap G ν C (D.symm t) = ASDGeometry.uniformizingMap G ν C' t) ∧
      let a := fun t : Model 4 => h (ASDGeometry.baseCoordinates t)
      let θ := fun t : Model 4 => normalPhase (ASDGeometry.normalProjection t)
      ContDiffOn ℝ ∞ (fun t => (a t : ℂ)) D.source ∧
      ContDiffOn ℝ ∞ (fun t => (a (D.symm t) : ℂ)) D.target ∧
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
                  (U (a s.val)).symm (T (U (a s.val) v))) := fourCoordinateChangesTransportTheCorrectedUnitaryFrames.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFourCoordinateChangesTransportTheCorrectedUnitaryFrames
