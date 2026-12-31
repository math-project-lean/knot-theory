import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

noncomputable section
open Set Filter Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAbelianReferencePreservesItsActualEndFirstLine
universe u

def ExpectedOriginalAbelianReferencePreservesItsActualEndFirstLine : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let Aref := S.reference.val.val
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    ∀ R : ℝ, 1 ≤ R →
    ∀ (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
      (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ]
        (E.Fiber q →L[ℂ] E.Fiber q)),
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => P q (s q))) →
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, Aref (fun p => P p (s p)) q v - P q (Aref s q v) = X q v (s q)) →
      (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), R < p.2.val →
        ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
          let q := ASDGeometry.endPoint G side p hp
          ∀ w : E.Fiber q,
            ASDReference.endCoefficient E side q (P q w) =
              WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then ASDReference.endCoefficient E side q w 0 else 0)) →
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), R < p.2.val →
        ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
          let q := ASDGeometry.endPoint G side p hp
          ∀ v : TangentSpace (𝓡 4) q, X q v = 0


open scoped Bundle BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence

open private originalFiberSmooth smoothOriginalSection_surjective_at
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

open private open_immersion_has_invertible_differential
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private def firstLineRead : SU2Model →L[ℝ] SU2Model :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then c 0 else 0)
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective
      funext i
      change (if i = 0 then x 0 + y 0 else 0) =
        (if i = 0 then x 0 else 0) + (if i = 0 then y 0 else 0)
      by_cases hi : i = 0 <;> simp [hi]
    map_smul' := by
      intro r x
      apply WithLp.ofLp_injective
      funext i
      change (if i = 0 then r • x 0 else 0) = r • (if i = 0 then x 0 else 0)
      by_cases hi : i = 0 <;> simp [hi] }

private theorem firstLineRead_apply (c : SU2Model) (i : Fin 2) :
    firstLineRead c i = if i = 0 then c 0 else 0 := rfl

private def boundaryRead (a : Matrix2) (c : SU2Model) : SU2Model :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 2, a i j * c j)

private theorem firstLineRead_commutes_diagonal (r : ℝ) (c : SU2Model) :
    firstLineRead (boundaryRead (r • BoundaryModel.generator) c) =
      boundaryRead (r • BoundaryModel.generator) (firstLineRead c) := by
  apply WithLp.ofLp_injective
  funext i
  change firstLineRead (boundaryRead (r • BoundaryModel.generator) c) i =
    ∑ j : Fin 2, (r • BoundaryModel.generator) i j * firstLineRead c j
  fin_cases i <;>
    simp [firstLineRead_apply, boundaryRead, BoundaryModel.generator, Fin.sum_univ_two]

/-- The original boundary connection preserves the given first-line subbundle
in each actual physical end frame, so the given correction derivative vanishes. -/
theorem the_original_abelian_reference_preserves_its_actual_end_first_line :
    ExpectedOriginalAbelianReferencePreservesItsActualEndFirstLine.{u} := by
  unfold ExpectedOriginalAbelianReferencePreservesItsActualEndFirstLine
  intro K disk ν omega S G E Aref
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ := E.fiberBundle
  let _ := E.realVectorBundle
  let _ := originalFiberSmooth E
  classical
  intro hGeom hAbelian R hR P X hPSmooth hDiff hReadP side p hpLate hp q v
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q w
  let ps : ASDAdjoint.OriginalSection E := fun x => P x (s x)
  have hps : ASDAdjoint.SmoothOriginalSection E ps := hPSmooth s hs
  let f := ASDGeometry.openEndMap (d := disk) side
  let e := if side then E.outer else E.inner
  let ep := e.pullback (FramedLine.complementInclusion G)
  have hMem : MemTrivializationAtlas e := by
    dsimp only [e]
    split <;> infer_instance
  let _ : MemTrivializationAtlas ep := ⟨⟨e, hMem, rfl⟩⟩
  have hLin : e.IsLinear ℂ := by
    dsimp only [e]
    split <;> infer_instance
  let _ := hLin
  have hOpen : Topology.IsOpenEmbedding f := by
    cases side
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hImm : IsImmersion Completion.ambientEndModel (𝓡 4) ∞ f := by
    cases side
    · exact G.innerOpenEnd_immersion
    · exact G.outerOpenEnd_immersion
  have hBase : f p ∈ e.baseSet := by
    cases side
    · exact E.inner_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
    · exact E.outer_end ⟨(p.1, Completion.positiveTimeToEndTime p.2), rfl⟩
  have hCoords (x : ASDGeometry.Complement G) (a : E.Fiber x) :
      ASDReference.endCoefficient E side x a = (e ⟨x.val,a⟩).2 := by
    cases side <;> rfl
  have hInject : Function.Injective (ASDReference.endCoefficient E side q) := by
    intro a b hab
    apply (e.continuousLinearEquivAt ℂ (f p) hBase).injective
    rw [hCoords, hCoords] at hab
    exact hab
  let inc : ASDGeometry.Complement G → Completion.Ambient disk := Subtype.val
  have hIncImm : IsImmersionAtOfComplement PUnit.{1} (𝓡 4) (𝓡 4) ∞ inc q :=
    IsImmersionAtOfComplement.of_opens G.complementOpen q
  have hInc : (mfderiv (𝓡 4) (𝓡 4) inc q).IsInvertible :=
    open_immersion_has_invertible_differential inc
      G.complementOpen.isOpen.isOpenEmbedding_subtypeVal q hIncImm.isImmersionAt
  have hFD : (mfderiv Completion.ambientEndModel (𝓡 4) f p).IsInvertible :=
    open_immersion_has_invertible_differential f hOpen p (hImm.isImmersionAt p)
  let t := (mfderiv Completion.ambientEndModel (𝓡 4) f p).inverse
    (mfderiv (𝓡 4) (𝓡 4) inc q v)
  have hPullback : (ASDGeometry.endVector G side p hp t : Model 4) = (v : Model 4) := by
    have hf : mfderiv Completion.ambientEndModel (𝓡 4) f p t =
        mfderiv (𝓡 4) (𝓡 4) inc q v :=
      (hFD.inverse_apply_eq.mp rfl).symm
    change (mfderiv (𝓡 4) (𝓡 4) inc q).inverse (mfderiv Completion.ambientEndModel (𝓡 4) f p t) = v
    rw [hf]
    exact hInc.inverse_apply_self v
  have hOff : IsOpen (f ⁻¹' (range (Completion.surfaceMap disk))ᶜ) :=
    G.surfaceClosed.isOpen_compl.preimage hOpen.continuous
  have hOffGerm : ∀ᶠ y in 𝓝 p, f y ∉ range (Completion.surfaceMap disk) :=
    hOff.mem_nhds hp
  have hLateGerm : ∀ᶠ y : UnitS3 × Completion.PositiveTime in 𝓝 p, R < y.2.val :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).mem_nhds hpLate
  let l : UnitS3 × Completion.PositiveTime → ASDGeometry.Complement G := fun y =>
    if hy : f y ∉ range (Completion.surfaceMap disk) then ASDGeometry.endPoint G side y hy else q
  have hlp : l p = q := dite_eq_left hp
  have hle : (inc ∘ l) =ᶠ[𝓝 p] f := by
    filter_upwards [hOffGerm] with y hy
    exact congrArg Subtype.val (show l y = ASDGeometry.endPoint G side y hy from dite_eq_left hy)
  have hl : ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ l p := by
    apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen l p).mp
    exact (hImm.isImmersionAt p).contMDiffAt.congr_of_eventuallyEq hle
  have hEndRead (a : ASDAdjoint.OriginalSection E) (y : UnitS3 × Completion.PositiveTime)
      (hy : f y ∉ range (Completion.surfaceMap disk)) :
      ASDReference.endSection E side a y =
        ASDReference.endCoefficient E side (ASDGeometry.endPoint G side y hy)
          (a (ASDGeometry.endPoint G side y hy)) := by
    unfold ASDReference.endSection
    rw [dite_eq_left hy]
  have hSmoothRead : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun x => (ep ⟨x, s x⟩).2) (l p) := by
    rw [hlp]
    exact (ep.contMDiffAt_section_iff (IB := 𝓡 4) hBase).mp (hs q)
  have hSmoothEnd : ContMDiffAt Completion.ambientEndModel 𝓘(ℝ, SU2Model) ∞
      (ASDReference.endSection E side s) p := by
    apply (hSmoothRead.comp p hl).congr_of_eventuallyEq
    filter_upwards [hOffGerm] with y hy
    rw [hEndRead s y hy]
    change ASDReference.endCoefficient E side (ASDGeometry.endPoint G side y hy)
      (s (ASDGeometry.endPoint G side y hy)) = (ep ⟨l y,s (l y)⟩).2
    rw [show l y = ASDGeometry.endPoint G side y hy from dite_eq_left hy]
    exact hCoords _ _
  have hGerm : ASDReference.endSection E side ps =ᶠ[𝓝 p]
      (fun y => firstLineRead (ASDReference.endSection E side s y)) := by
    filter_upwards [hOffGerm, hLateGerm] with y hy hyLate
    rw [hEndRead ps y hy, hEndRead s y hy]
    exact hReadP side y hyLate hy _
  have hDerivative : mvfderiv Completion.ambientEndModel (ASDReference.endSection E side ps) p t =
      firstLineRead (mvfderiv Completion.ambientEndModel (ASDReference.endSection E side s) p t) := by
    rw [mvfderiv_eq_of_eventuallyEq _ hGerm,
      clm_mvfderiv_comp Completion.ambientEndModel firstLineRead (hSmoothEnd.mdifferentiableAt (by simp))]
    rfl
  let a := ASDGeometry.endBoundaryPoint G side p hp
  let b := ASDGeometry.endSpatialVector G side p hp t
  let m : Matrix2 := (S.boundary side).val a b
  obtain ⟨r, hr⟩ := (hAbelian side).2 a b
  have hDiag : m = r • BoundaryModel.generator := hr
  have hEnds := ASDSetup.Raw.GeometryConditions.ends hGeom
  unfold ASDReference.EndReferenceCondition at hEnds
  have hEndPreserve :
      Aref ps q (ASDGeometry.endVector G side p hp t) =
        P q (Aref s q (ASDGeometry.endVector G side p hp t)) := by
    apply hInject
    rw [hReadP side p hpLate hp]
    change ASDReference.endCoefficient E side q (Aref ps q (ASDGeometry.endVector G side p hp t)) =
      firstLineRead (ASDReference.endCoefficient E side q (Aref s q (ASDGeometry.endVector G side p hp t)))
    rw [hEnds side ps hps p (lt_of_le_of_lt hR hpLate) hp t,
      hEnds side s hs p (lt_of_le_of_lt hR hpLate) hp t]
    change mvfderiv Completion.ambientEndModel (ASDReference.endSection E side ps) p t +
      boundaryRead m (ASDReference.endSection E side ps p) =
      firstLineRead (mvfderiv Completion.ambientEndModel (ASDReference.endSection E side s) p t +
        boundaryRead m (ASDReference.endSection E side s p))
    rw [hDerivative, hGerm.self_of_nhds, map_add, hDiag, firstLineRead_commutes_diagonal]
  have hPreserve : Aref ps q v = P q (Aref s q v) := by
    rw [← hPullback]
    exact hEndPreserve
  have hRead := hDiff s hs q v
  change Aref ps q v - P q (Aref s q v) = X q v (s q) at hRead
  change X q v w = 0
  rw [← hsq, ← hRead, hPreserve, sub_self]


end KnotHolonomy.ProofExecution20261113.OriginalAbelianReferencePreservesItsActualEndFirstLine
