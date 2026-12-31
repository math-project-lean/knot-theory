import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceKeepsItsActualBoundaryConnections
universe u

open scoped Bundle
open private complement_inclusion_has_invertible_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms

set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option linter.style.haveILetI false

private structure SectionDictionaries (M : Type) [TopologicalSpace M] (V : M → Type u) where
  [normedFiber : ∀ q, NormedAddCommGroup (V q)]
  [totalTopology : TopologicalSpace (TotalSpace SU2Model V)]
  [fiberBundle : FiberBundle SU2Model V]

private def smoothPullbackSection {M P : Type} [TopologicalSpace M] [TopologicalSpace P]
    (inc : C(P, M)) {V : M → Type u} (Q : SectionDictionaries M V)
    (A : ChartedSpace (Model 4) P) (s : ∀ p, V (inc p)) : Prop := by
  letI := Q.normedFiber
  letI := Q.totalTopology
  letI := Q.fiberBundle
  letI := A
  letI := FiberBundle.pullback (F := SU2Model) (E := V) inc
  exact ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
    (fun p => (⟨p, s p⟩ : TotalSpace SU2Model (inc *ᵖ V)))

private theorem smooth_section_through_identity {M P : Type} [TopologicalSpace M] [TopologicalSpace P]
    (inc : C(P, M)) {V V' : M → Type u}
    (Q : SectionDictionaries M V) (Q' : SectionDictionaries M V') (hV : V' = V)
    (hN : HEq Q'.normedFiber Q.normedFiber) (hT : HEq Q'.totalTopology Q.totalTopology)
    (hF : HEq Q'.fiberBundle Q.fiberBundle)
    (A B : ChartedSpace (Model 4) P)
    (hAB : @ContMDiff ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) P _ A
      (Model 4) _ _ (Model 4) _ (𝓡 4) P _ B ∞ id)
    (s : ∀ p, V' (inc p)) (hs : smoothPullbackSection inc Q' B s) :
    smoothPullbackSection inc Q A (fun p => cast (congrFun hV (inc p)) (s p)) := by
  cases hV
  cases Q
  rename_i n t f
  cases Q'
  rename_i n' t' f'
  cases hN
  cases hT
  cases hF
  letI := n
  letI := t
  letI := f
  letI := FiberBundle.pullback (F := SU2Model) (E := V) inc
  let I := 𝓡 4
  let coords (a p : P) : SU2Model :=
    ((trivializationAt SU2Model (inc *ᵖ V) a) ⟨p, s p⟩).2
  have hRead (C : ChartedSpace (Model 4) P) (a : P) :
      letI := C
      ContMDiffAt I (I.prod 𝓘(ℝ, SU2Model)) ∞
         (fun p => (⟨p, s p⟩ : TotalSpace SU2Model (inc *ᵖ V))) a ↔
      ContMDiffAt I 𝓘(ℝ, SU2Model) ∞ (coords a) a := by
    letI := C
    exact Bundle.contMDiffAt_section a
  have hB : letI := B; ContMDiff I (I.prod 𝓘(ℝ, SU2Model)) ∞
      (fun p => (⟨p, s p⟩ : TotalSpace SU2Model (inc *ᵖ V))) := hs
  change letI := A; ContMDiff I (I.prod 𝓘(ℝ, SU2Model)) ∞
    (fun p => (⟨p, s p⟩ : TotalSpace SU2Model (inc *ᵖ V)))
  intro a
  have h := @ContMDiffAt.comp ℝ _ (Model 4) _ _ (Model 4) _ I P _
    (Model 4) _ _ (Model 4) _ I P _ SU2Model _ _ SU2Model _ 𝓘(ℝ, SU2Model)
    SU2Model _ A B _ id ∞ (coords a) a ((hRead B a).mp (hB a)) (hAB a)
  exact (hRead A a).mpr h

private theorem framed_coefficient_eq {M : Type} [TopologicalSpace M] {V V' : M → Type u}
    (hV : V' = V) (t : TopologicalSpace (TotalSpace SU2Model V))
    (t' : TopologicalSpace (TotalSpace SU2Model V')) (hT : HEq t' t)
    (e : letI := t; Trivialization SU2Model (π SU2Model V))
    (e' : letI := t'; Trivialization SU2Model (π SU2Model V'))
    (hFrame : HEq e' e) (q : M) {v : V q} {v' : V' q} (hv : HEq v' v) :
    (letI := t'; (e' ⟨q, v'⟩).2) = (letI := t; (e ⟨q, v⟩).2) := by
  cases hV
  cases hT
  cases hFrame
  cases hv
  rfl

/-- The same end sections and their exact boundary connection equations
are preserved by the literal identity between the charted complements. -/
theorem the_same_open_reference_keeps_the_actual_boundary_connections :
    ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
      (Aref : ASDConfiguration.SmoothSU2Connection E)
      (Aref' : ASDConfiguration.SmoothSU2Connection E')
      (Bdy : ASDReference.BoundaryConnections (K := K)),
      let M := Completion.Ambient d
      let A := G.ambientCharts
      let B := G'.ambientCharts
      let outer := Completion.outerEnd d
      let inner := Completion.innerEndMap d
      let oldBundle := @FramedSU2BundleData.bundle M _ A outer inner E
      let newBundle := @FramedSU2BundleData.bundle M _ B outer inner E'
      let evalComp {J : Completion.Geometry d} (F : FramedSU2Bundle.{u} d J)
          (C : ASDConfiguration.SmoothSU2Connection F) (s : ASDConfiguration.Section F)
          (p : ASDGeometry.Complement J) (z : Model 4) : F.Fiber p :=
        letI := J.ambientCharts
        C.val.val s p z
      let Z := Model 4
      let P := ASDGeometry.Complement G
      let P' := ASDGeometry.Complement G'
      let dId := fun q : P' =>
        @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
          (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
          (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
      ∀ (hF : E'.AmbientFiber = E.AmbientFiber),
        B.atlas = A.atlas →
        HEq (@NativeSU2Bundle.normedFiber M _ B newBundle)
          (@NativeSU2Bundle.normedFiber M _ A oldBundle) →
        HEq (@NativeSU2Bundle.hermitianFiber M _ B newBundle)
          (@NativeSU2Bundle.hermitianFiber M _ A oldBundle) →
        HEq (@NativeSU2Bundle.realNormedFiber M _ B newBundle)
          (@NativeSU2Bundle.realNormedFiber M _ A oldBundle) →
        HEq (@NativeSU2Bundle.scalarTower M _ B newBundle)
          (@NativeSU2Bundle.scalarTower M _ A oldBundle) →
        HEq (@NativeSU2Bundle.totalTopology M _ B newBundle)
          (@NativeSU2Bundle.totalTopology M _ A oldBundle) →
        HEq (@NativeSU2Bundle.fiberBundle M _ B newBundle)
          (@NativeSU2Bundle.fiberBundle M _ A oldBundle) →
        HEq (@NativeSU2Bundle.realVectorBundle M _ B newBundle)
          (@NativeSU2Bundle.realVectorBundle M _ A oldBundle) →
        HEq (@FramedSU2BundleData.outer M _ B outer inner E') (@FramedSU2BundleData.outer M _ A outer inner E) →
        HEq (@FramedSU2BundleData.inner M _ B outer inner E') (@FramedSU2BundleData.inner M _ A outer inner E) →
        (∀ (s : ASDConfiguration.Section E) (q : P') (z : Z),
          let s' : ASDConfiguration.Section E' := fun p => cast (congrFun hF.symm p.val) (s p)
          HEq (evalComp E' Aref' s' q z) (evalComp E Aref s q (dId q z))) →
        ASDReference.EndReferenceCondition E Bdy Aref →
        ASDReference.EndReferenceCondition E' Bdy Aref' := by
  classical
  intro K d G G' E E' Aref Aref' Bdy M A B outer inner oldBundle newBundle evalComp Z P P' dId
    hF hAtlas hNorm _ _ _ hTop hFB _ hOuter hInner hEval hReference
  let I := 𝓡 4
  let AO := ASDGeometry.complementCharts G
  let BO := ASDGeometry.complementCharts G'
  obtain ⟨eAmbient, heAmbient⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      M A B G.ambientManifold hAtlas
  have hBA : @ContMDiff ℝ _ Z _ _ Z _ I M _ B Z _ _ Z _ I M _ A ∞ id := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I M _ A M _ B ∞ eAmbient
    rw [heAmbient] at h
    exact h
  obtain ⟨eOpen, heOpen, hIncl⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      M A B G.complementOpen G.ambientManifold G'.ambientManifold hAtlas
  have hAOBO : @ContMDiff ℝ _ Z _ _ Z _ I P _ AO Z _ _ Z _ I P _ BO ∞ id := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I P _ BO P _ AO ∞ eOpen
    rw [heOpen] at h
    exact h
  let IA (q : P) :=
    @mfderiv ℝ _ Z _ _ Z _ I P (ASDGeometry.complementTopology G) AO Z _ _ Z _ I M _ A
      (Subtype.val : P → M) q
  let IB (q : P') :=
    @mfderiv ℝ _ Z _ _ Z _ I P' (ASDGeometry.complementTopology G') BO Z _ _ Z _ I M _ B
      (Subtype.val : P' → M) q
  let J (p : M) := @mfderiv ℝ _ Z _ _ Z _ I M _ B Z _ _ Z _ I M _ A (id : M → M) p
  have hEnd (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
      (v : TangentSpace Completion.ambientEndModel p) :
      dId (ASDGeometry.endPoint G' side p hp) (ASDGeometry.endVector G' side p hp v) =
        ASDGeometry.endVector G side p hp v := by
    letI := B
    let f := ASDGeometry.openEndMap (d := d) side
    let q := ASDGeometry.endPoint G' side p hp
    have hImm : IsImmersion Completion.ambientEndModel I ∞ f := by
      cases side
      · exact G'.innerOpenEnd_immersion
      · exact G'.outerOpenEnd_immersion
    have hf := (hImm.isImmersionAt p).contMDiffAt.mdifferentiableAt (by simp)
    have hDiff := @ContMDiff.mdifferentiableAt ℝ _ Z _ _ Z _ I M _ B
      Z _ _ Z _ I M _ A id (f p) ∞ hBA (by simp)
    let dfB := mfderiv Completion.ambientEndModel I f p v
    let dfA := @mfderiv ℝ _ _ _ _ _ _ Completion.ambientEndModel _ _ _
      Z _ _ Z _ I M _ A f p v
    let w := (IB q).inverse dfB
    have hChain := @mfderiv_comp ℝ _ _ _ _ _ _ Completion.ambientEndModel _ _ _
      Z _ _ Z _ I M _ B Z _ _ Z _ I M _ A f p id hDiff hf
    have hApply : J q.val dfB = dfA := (DFunLike.congr_fun hChain v).symm
    have hCompat : (IA q).comp (dId q) = (J q.val).comp (IB q) := hIncl q
    have hEq : IA q (dId q w) = J q.val (IB q w) := DFunLike.congr_fun hCompat w
    have hInvA : (IA q).IsInvertible := complement_inclusion_has_invertible_derivative G q
    have hInvB : (IB q).IsInvertible := complement_inclusion_has_invertible_derivative G' q
    have hBw : IB q w = dfB := hInvB.self_apply_inverse dfB
    rw [hBw] at hEq
    apply hInvA.injective
    change IA q (dId q w) = IA q ((IA q).inverse dfA)
    rw [hInvA.self_apply_inverse, hEq]
    exact hApply
  let Q : SectionDictionaries M E.AmbientFiber :=
    { normedFiber := @NativeSU2Bundle.normedFiber M _ A oldBundle
      totalTopology := @NativeSU2Bundle.totalTopology M _ A oldBundle
      fiberBundle := @NativeSU2Bundle.fiberBundle M _ A oldBundle }
  let Q' : SectionDictionaries M E'.AmbientFiber :=
    { normedFiber := @NativeSU2Bundle.normedFiber M _ B newBundle
      totalTopology := @NativeSU2Bundle.totalTopology M _ B newBundle
      fiberBundle := @NativeSU2Bundle.fiberBundle M _ B newBundle }
  have hCoeff (side : Bool) (q : P') (v' : E'.Fiber q) (v : E.Fiber q)
      (hv : HEq v' v) :
      ASDReference.endCoefficient E' side q v' = ASDReference.endCoefficient E side q v := by
    cases side
    · exact framed_coefficient_eq hF Q.totalTopology Q'.totalTopology hTop
        (@FramedSU2BundleData.inner M _ A outer inner E)
        (@FramedSU2BundleData.inner M _ B outer inner E') hInner q.val hv
    · exact framed_coefficient_eq hF Q.totalTopology Q'.totalTopology hTop
        (@FramedSU2BundleData.outer M _ A outer inner E)
        (@FramedSU2BundleData.outer M _ B outer inner E') hOuter q.val hv
  intro side s' hs' p ht hp v
  let s : ASDConfiguration.Section E := fun q => cast (congrFun hF q.val) (s' q)
  have hs : ASDConfiguration.SmoothSection E s :=
    smooth_section_through_identity (FramedLine.complementInclusion G) Q Q' hF hNorm hTop hFB
      AO BO hAOBO s' hs'
  have hSection : ASDReference.endSection E' side s' = ASDReference.endSection E side s := by
    funext x
    by_cases hx : ASDGeometry.openEndMap (d := d) side x ∉ range (Completion.surfaceMap d)
    · let q := ASDGeometry.endPoint G' side x hx
      have hValue : HEq (s' q) (s q) := (cast_heq (congrFun hF q.val) (s' q)).symm
      simp only [ASDReference.endSection, dite_eq_left hx]
      change ASDReference.endCoefficient E' side q (s' q) =
        ASDReference.endCoefficient E side q (s q)
      exact hCoeff side q (s' q) (s q) hValue
    · simp only [ASDReference.endSection, dite_eq_right hx]
  let sBack : ASDConfiguration.Section E' := fun q => cast (congrFun hF.symm q.val) (s q)
  have hBack : sBack = s' := by
    funext q
    change cast (congrFun hF.symm q.val) (cast (congrFun hF q.val) (s' q)) = s' q
    simp
  let q := ASDGeometry.endPoint G' side p hp
  let v' := ASDGeometry.endVector G' side p hp v
  let vOld := ASDGeometry.endVector G side p hp v
  have hRefValue : HEq (evalComp E' Aref' s' q v') (evalComp E Aref s q vOld) := by
    have h := hEval s q v'
    change HEq (evalComp E' Aref' sBack q v') (evalComp E Aref s q (dId q v')) at h
    rw [hBack, show dId q v' = vOld from hEnd side p hp v] at h
    exact h
  have hRefCoeff := hCoeff side q _ _ hRefValue
  change ASDReference.endCoefficient E' side q (evalComp E' Aref' s' q v') = _
  rw [hRefCoeff, hSection]
  exact hReference side s hs p ht hp v

#print axioms the_same_open_reference_keeps_the_actual_boundary_connections

end KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceKeepsItsActualBoundaryConnections
