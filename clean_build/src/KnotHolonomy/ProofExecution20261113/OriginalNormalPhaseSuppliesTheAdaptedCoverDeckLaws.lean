import KnotHolonomy.ProofExecution20261113.OriginalNormalPhaseGivesSmoothUnitaryEvaluation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDAdjoint

open OriginalNormalPhaseGivesSmoothUnitaryEvaluation

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalPhaseSuppliesTheAdaptedCoverDeckLaws

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {K : Representative} {d : ImmersedDisk K}

private theorem lastPair (z : Model 4) (a : Model 2) :
    (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion a) 2 = a 0 ∧
    (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion a) 3 = a 1 := by
  have ht : ASDGeometry.tangentialProjection z 2 = 0 ∧
      ASDGeometry.tangentialProjection z 3 = 0 := by
    simp [ASDGeometry.tangentialProjection, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hn : ASDGeometry.normalInclusion a 2 = a 0 ∧
      ASDGeometry.normalInclusion a 3 = a 1 := by
    simp [ASDGeometry.normalInclusion, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  simp only [PiLp.add_apply, ht.1, ht.2, hn.1, hn.2, zero_add, and_self]

private theorem zeroPair (a : Model 2) : (a 0 = 0 ∧ a 1 = 0) ↔ a = 0 := by
  constructor
  · rintro ⟨h₀, h₁⟩
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

/-- The zero locus of the last two coordinates is detected by the radius
of the actual covered normal vector, even at a branch point. -/
private theorem coveredAxis (ν : ℕ) (z : Model 4) :
    (ASDGeometry.normalUniformizingCoordinates ν z 2 = 0 ∧
      ASDGeometry.normalUniformizingCoordinates ν z 3 = 0) ↔
      ASDGeometry.normalProjection z = 0 := by
  let a := NormalCone.coverMap ν (ASDGeometry.normalProjection z)
  have ha : a = 0 ↔ ASDGeometry.normalProjection z = 0 := by
    have hNorm : ‖a‖ = ‖ASDGeometry.normalProjection z‖ :=
      NormalCone.coverMap_norm ν (ASDGeometry.normalProjection z)
    exact ⟨fun h => norm_eq_zero.mp (hNorm.symm.trans (norm_eq_zero.mpr h)),
      fun h => norm_eq_zero.mp (hNorm.trans (norm_eq_zero.mpr h))⟩
  have hc := lastPair z a
  exact ((and_congr (iff_of_eq (congrArg (fun x : ℝ => x = 0) hc.1))
    (iff_of_eq (congrArg (fun x : ℝ => x = 0) hc.2))).trans (zeroPair a)).trans ha

/-- Use the chart's surface equation only where its source is known.
This determines the original preimage and its topology simultaneously. -/
private theorem actualSources (G : Completion.Geometry d) (ν : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G) :
    IsOpen (ASDGeometry.uniformizingSource G ν C) ∧
    (∀ z : Model 4, z ∈ OffAxisSource (G := G) ν C ↔
      z ∈ ASDGeometry.uniformizingSource G ν C ∧ ASDGeometry.normalProjection z ≠ 0) ∧
    IsOpen (OffAxisSource (G := G) ν C) := by
  have hSource := ASDGeometry.uniformizingSource_isOpen G ν C
  have hRead (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource G ν C) :
      ASDGeometry.uniformizingMap G ν C z ∈ range (Completion.surfaceMap d) ↔
        ASDGeometry.normalProjection z = 0 :=
    (C.surface_iff (ASDGeometry.normalUniformizingCoordinates ν z) hz).trans (coveredAxis ν z)
  have hOff (z : Model 4) : z ∈ OffAxisSource (G := G) ν C ↔
      z ∈ ASDGeometry.uniformizingSource G ν C ∧ ASDGeometry.normalProjection z ≠ 0 := by
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨hz, fun he => h ((hRead z hz).mpr he)⟩
    · rintro ⟨hz, h⟩
      exact ⟨hz, fun he => h ((hRead z hz).mp he)⟩
  have hSet : OffAxisSource (G := G) ν C =
      ASDGeometry.uniformizingSource G ν C ∩
        {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} :=
    Set.ext hOff
  refine ⟨hSource, hOff, ?_⟩
  rw [hSet]
  exact hSource.inter (isOpen_ne_fun ASDGeometry.normalProjection.continuous continuous_const)

/-- The map to the genuine open complement is smooth by the smoothness
of its ambient representative, restricted to the open source. -/
private theorem smoothCoverPoint (G : Completion.Geometry d) (ν : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G)
    (hOpen : IsOpen (OffAxisSource (G := G) ν C))
    (hN : ∀ z : OffAxisSource (G := G) ν C, ASDGeometry.normalProjection z.val ≠ 0) :
    let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) ν C, hOpen⟩
    ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞ (fun z : O => coverPoint ν C z) := by
  let _ := G.ambientCharts
  let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) ν C, hOpen⟩
  let q : O → G.complementOpen := fun z => coverPoint ν C z
  have hAmbient : ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞
      (Subtype.val ∘ q) := by
    intro z
    exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
      (U := O) (x := z) (f := ASDGeometry.uniformizingMap G ν C)).mpr
        (ASDGeometry.uniformizingMap_contMDiffAt G ν C z.property.1 (hN z))
  exact (ContMDiff.subtypeVal_comp_iff (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
    G.complementOpen q).mp hAmbient

/-- Restrict one ambient evaluation to the product chart. Keep the open
set and the evaluation abstract during model and instance inference. -/
private theorem restrictEvaluation (O : TopologicalSpace.Opens (Model 4))
    (F : Model 4 × SU2Model → SU2Model)
    (hF : ∀ (z : O) (v : SU2Model), ContDiffAt ℝ ∞ F (z.val, v)) :
    ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      𝓘(ℝ, SU2Model) ∞ (fun p : O × SU2Model => F (p.1.val, p.2)) := by
  let j : O × SU2Model → Model 4 × SU2Model := fun p => (p.1.val, p.2)
  have hVal : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞
      (Subtype.val : O → Model 4) := contMDiff_subtype_val
  have hFst : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      𝓘(ℝ, Model 4) ∞ (Prod.fst : O × SU2Model → O) := contMDiff_fst
  have hSnd : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      𝓘(ℝ, SU2Model) ∞ (Prod.snd : O × SU2Model → SU2Model) := contMDiff_snd
  have hj : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      𝓘(ℝ, Model 4 × SU2Model) ∞ j :=
    (hVal.comp (f := Prod.fst) hFst).prodMk_space hSnd
  intro p
  have hAt : ContMDiffAt 𝓘(ℝ, Model 4 × SU2Model) 𝓘(ℝ, SU2Model) ∞ F (j p) :=
    (hF p.1 p.2).contMDiffAt
  exact ContMDiffAt.comp (f := j) (g := F) p hAt (hj p)

private theorem evaluationGraph (O : TopologicalSpace.Opens (Model 4))
    (F : O × SU2Model → SU2Model)
    (hF : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) 𝓘(ℝ, SU2Model) ∞ F) :
    ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p : O × SU2Model => (p.1, F p)) ∧
    ∀ f : O → SU2Model, ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ f →
      ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ (fun z => F (z, f z)) := by
  have hFst : ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
      𝓘(ℝ, Model 4) ∞ (Prod.fst : O × SU2Model → O) := contMDiff_fst
  refine ⟨hFst.prodMk hF, ?_⟩
  intro f hf
  have hId : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) ∞ (id : O → O) := contMDiff_id
  exact ContMDiff.comp (f := fun z : O => (z, f z)) (g := F) hF (hId.prodMk hf)

/-- Pull the Euclidean evaluations back along the open inclusion times
the identity. The product model in the domain is the one used by the
inverse frame. Evaluating on a moving section uses its graph. -/
private theorem smoothOnChart (G : Completion.Geometry d) (ν : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G)
    (hOpen : IsOpen (OffAxisSource (G := G) ν C))
    (hN : ∀ z : OffAxisSource (G := G) ν C, ASDGeometry.normalProjection z.val ≠ 0)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hSmooth : ∀ (z : Model 4) (v : SU2Model), ASDGeometry.normalProjection z ≠ 0 →
      ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model =>
        U (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1)) p.2) (z, v) ∧
      ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model =>
        (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1))).symm p.2)
        (z, v)) :
    (let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) ν C, hOpen⟩
     let θ := fun z : O => CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val)
     ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞ (fun z : O => coverPoint ν C z) ∧
     ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
       ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) ∞
       (fun p : O × SU2Model => (p.1, U (θ p.1) p.2)) ∧
     ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
       ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) ∞
       (fun p : O × SU2Model => (p.1, (U (θ p.1)).symm p.2)) ∧
     (∀ f : O → SU2Model, ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ f →
       ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ (fun z => U (θ z) (f z)) ∧
       ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ (fun z => (U (θ z)).symm (f z)))) := by
  let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) ν C, hOpen⟩
  let F : Model 4 × SU2Model → SU2Model := fun p =>
    U (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1)) p.2
  let B : Model 4 × SU2Model → SU2Model := fun p =>
    (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1))).symm p.2
  have hF := restrictEvaluation O F (fun z v => (hSmooth z.val v (hN z)).1)
  have hB := restrictEvaluation O B (fun z v => (hSmooth z.val v (hN z)).2)
  have hForward := evaluationGraph O (fun p => F (p.1.val, p.2)) hF
  have hBackward := evaluationGraph O (fun p => B (p.1.val, p.2)) hB
  exact ⟨smoothCoverPoint G ν C hOpen hN, hForward.1, hBackward.1,
    fun f hf => ⟨hForward.2 f hf, hBackward.2 f hf⟩⟩

/-- The same isometries work on every adapted chart. No bundle frame,
orbifold atlas or choice of honest section is assumed here. -/
theorem normalPhaseSuppliesTheAdaptedCoverDeckLaws :
∀ (ν ell : ℕ), 0 < ν →
    ∃ U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model,
      (∀ (c : Circle) (v : SU2Model),
        U c v = WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          ((CompatibleCover.deckGauge ell c :
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j)) ∧
      (∀ (c : Circle) (v : SU2Model),
        U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
        U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) ∧
      (∀ (c : Circle) (v : SU2Model),
        (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
        (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) ∧
      (∀ (c : Circle) (v : SU2Model),
        U c (WithLp.toLp 2 ![v 0, 0]) = WithLp.toLp 2 ![U c v 0, 0] ∧
        (U c).symm (WithLp.toLp 2 ![v 0, 0]) = WithLp.toLp 2 ![(U c).symm v 0, 0]) ∧
      (∀ (z : Model 4) (v : SU2Model), ASDGeometry.normalProjection z ≠ 0 →
        ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model =>
          U (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1)) p.2) (z, v) ∧
        ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model =>
          (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1))).symm p.2)
          (z, v)) ∧
      ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
        (C : ASDGeometry.AdaptedNormalChart G),
        IsOpen (ASDGeometry.uniformizingSource G ν C) ∧
        (∀ z : Model 4, z ∈ OffAxisSource (G := G) ν C ↔
          z ∈ ASDGeometry.uniformizingSource G ν C ∧ ASDGeometry.normalProjection z ≠ 0) ∧
        (∀ (k : ℤ) (z : Model 4),
          z ∈ ASDGeometry.uniformizingSource G ν C →
          deckCoordinates ν k z ∈ ASDGeometry.uniformizingSource G ν C) ∧
        (∀ (k : ℤ) (z : Model 4),
          z ∈ ASDGeometry.uniformizingSource G ν C →
          ASDGeometry.uniformizingMap G ν C (deckCoordinates ν k z) =
            ASDGeometry.uniformizingMap G ν C z) ∧
        (∀ (k : ℤ) (z : Model 4), z ∈ OffAxisSource (G := G) ν C →
          deckCoordinates ν k z ∈ OffAxisSource (G := G) ν C) ∧
        (∀ (k : ℤ) (z w : OffAxisSource (G := G) ν C),
          w.val = deckCoordinates ν k z.val →
          coverPoint ν C w = coverPoint ν C z ∧
          CompatibleCover.normalPhase (ASDGeometry.normalProjection w.val) =
            deckCircle ν k * CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val) ∧
          (∀ v : SU2Model,
            U (CompatibleCover.normalPhase (ASDGeometry.normalProjection w.val)) v =
              deckUnitaryAction ν ell k
                (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val)) v)) ∧
          (∀ v : SU2Model,
            (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection w.val))).symm v =
              (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val))).symm
                (deckUnitaryAction ν ell (-k) v)) ∧
          (∀ v : SU2Model,
            (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection w.val))).symm
              (deckUnitaryAction ν ell k v) =
            (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val))).symm v)) ∧
        IsOpen (OffAxisSource (G := G) ν C) ∧
        ∀ hOpen : IsOpen (OffAxisSource (G := G) ν C),
        (let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) ν C, hOpen⟩
         let θ := fun z : O => CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val)
         ContMDiff 𝓘(ℝ, Model 4) (𝓡 4) ∞ (fun z : O => coverPoint ν C z) ∧
         ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
           ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) ∞
           (fun p : O × SU2Model => (p.1, U (θ p.1) p.2)) ∧
         ContMDiff ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model))
           ((𝓘(ℝ, Model 4)).prod 𝓘(ℝ, SU2Model)) ∞
           (fun p : O × SU2Model => (p.1, (U (θ p.1)).symm p.2)) ∧
         (∀ f : O → SU2Model, ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ f →
           ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ (fun z => U (θ z) (f z)) ∧
           ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, SU2Model) ∞ (fun z => (U (θ z)).symm (f z)))) := by
  intro ν ell hν
  obtain ⟨U, hMatrix, hU, hInv, hLine, hSmooth, hProjections, hRotate⟩ :=
    normalPhaseGivesSmoothUnitaryEvaluation ν ell hν
  refine ⟨U, hMatrix, hU, hInv, hLine, hSmooth, ?_⟩
  intro K d G C
  obtain ⟨hSource, hOff, hOpen⟩ := actualSources G ν C
  have hN : ∀ z : OffAxisSource (G := G) ν C, ASDGeometry.normalProjection z.val ≠ 0 :=
    fun z => ((hOff z.val).mp z.property).2
  have hDeckSource (k : ℤ) (z : Model 4)
      (hz : z ∈ ASDGeometry.uniformizingSource G ν C) :
      deckCoordinates ν k z ∈ ASDGeometry.uniformizingSource G ν C := by
    change ASDGeometry.normalUniformizingCoordinates ν (deckCoordinates ν k z) ∈ C.chart.source
    rw [(hProjections k z).2.2]
    exact hz
  have hDeckBase (k : ℤ) (z : Model 4) :
      ASDGeometry.uniformizingMap G ν C (deckCoordinates ν k z) =
        ASDGeometry.uniformizingMap G ν C z :=
    congrArg C.chart (hProjections k z).2.2
  have hDeckOff (k : ℤ) (z : Model 4) (hz : z ∈ OffAxisSource (G := G) ν C) :
      deckCoordinates ν k z ∈ OffAxisSource (G := G) ν C := by
    obtain ⟨hSourceZ, hNZ⟩ := (hOff z).mp hz
    exact (hOff _).mpr ⟨hDeckSource k z hSourceZ, (hRotate k z hNZ).1⟩
  refine ⟨hSource, hOff, hDeckSource, fun k z _hz => hDeckBase k z, hDeckOff, ?_,
    hOpen, fun h => smoothOnChart G ν C h hN U hSmooth⟩
  intro k z w hw
  have hPoint : coverPoint ν C w = coverPoint ν C z := by
    have hMap := (congrArg (ASDGeometry.uniformizingMap G ν C) hw).trans (hDeckBase k z.val)
    change (coverPoint ν C w : G.complementOpen) = (coverPoint ν C z : G.complementOpen)
    exact Subtype.ext hMap
  obtain ⟨_hNormal, hPhase, hForward, hBackward⟩ := hRotate k z.val (hN z)
  refine ⟨hPoint, ?_⟩
  rw [hw]
  refine ⟨hPhase, hForward, hBackward, ?_⟩
  -- For the inverse frame the vector at the second point is already
  -- transformed. Cancel using the common isometry at the first point.
  intro v
  let c := CompatibleCover.normalPhase (ASDGeometry.normalProjection z.val)
  let c' := CompatibleCover.normalPhase
    (ASDGeometry.normalProjection (deckCoordinates ν k z.val))
  change (U c').symm (deckUnitaryAction ν ell k v) = (U c).symm v
  have hTransport :
      U c' ((U c).symm v) = deckUnitaryAction ν ell k v := by
    calc
      U c' ((U c).symm v) =
          deckUnitaryAction ν ell k (U c ((U c).symm v)) :=
        hForward ((U c).symm v)
      _ = deckUnitaryAction ν ell k v := by
        rw [LinearIsometryEquiv.apply_symm_apply]
  rw [← hTransport, LinearIsometryEquiv.symm_apply_apply]

end KnotHolonomy.ProofExecution20261113.OriginalNormalPhaseSuppliesTheAdaptedCoverDeckLaws
