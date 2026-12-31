import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism

noncomputable section
open Bundle Manifold Set TopologicalSpace
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientReferenceKeepsItsActualParallelNormalReduction
universe u

private structure ReductionDictionaries (M : Type) [TopologicalSpace M] (V : M → Type u) where
  [normedFiber : ∀ q, NormedAddCommGroup (V q)]
  [hermitianFiber : ∀ q, InnerProductSpace ℂ (V q)]
  [realNormedFiber : ∀ q, NormedSpace ℝ (V q)]
  [scalarTower : ∀ q, IsScalarTower ℝ ℂ (V q)]
  [totalTopology : TopologicalSpace (TotalSpace SU2Model V)]
  [fiberBundle : FiberBundle SU2Model V]
  [realVectorBundle : VectorBundle ℝ SU2Model V]

private def framedDictionaries {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) :
    ReductionDictionaries (Completion.Ambient d) E.AmbientFiber := by
  letI := G.ambientCharts
  let N := E.bundle
  exact {
    normedFiber := N.normedFiber
    hermitianFiber := N.hermitianFiber
    realNormedFiber := N.realNormedFiber
    scalarTower := N.scalarTower
    totalTopology := N.totalTopology
    fiberBundle := N.fiberBundle
    realVectorBundle := N.realVectorBundle }

private theorem same_reduction_dictionaries {M : Type} [TopologicalSpace M]
    {V V' : M → Type u} (hV : V' = V)
    (Q : ReductionDictionaries M V) (Q' : ReductionDictionaries M V')
    (hN : HEq Q'.normedFiber Q.normedFiber)
    (hH : HEq Q'.hermitianFiber Q.hermitianFiber)
    (hR : HEq Q'.realNormedFiber Q.realNormedFiber)
    (hS : HEq Q'.scalarTower Q.scalarTower)
    (hT : HEq Q'.totalTopology Q.totalTopology)
    (hF : HEq Q'.fiberBundle Q.fiberBundle)
    (hB : HEq Q'.realVectorBundle Q.realVectorBundle) : HEq Q' Q := by
  cases hV
  cases Q
  cases Q'
  cases hN
  cases hH
  cases hR
  cases hS
  cases hT
  cases hF
  cases hB
  rfl

private def reductionCov {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReductionDictionaries M V) (A : ChartedSpace (Model 4) M) : Type _ := by
  letI := A
  letI := Q.normedFiber
  letI := Q.realNormedFiber
  letI := Q.totalTopology
  letI := Q.fiberBundle
  letI := Q.realVectorBundle
  exact CovariantDerivative (𝓡 4) SU2Model V

private def reductionRead {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReductionDictionaries M V) (A : ChartedSpace (Model 4) M)
    (D : reductionCov Q A) (s : ∀ p, V p) (q : M) (z : Model 4) : V q := by
  letI := A
  letI := Q.normedFiber
  letI := Q.realNormedFiber
  letI := Q.totalTopology
  letI := Q.fiberBundle
  letI := Q.realVectorBundle
  exact (show CovariantDerivative (𝓡 4) SU2Model V from D) s q z

private def projectionType {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReductionDictionaries M V) (U : Opens M) : Type _ := by
  letI := Q.normedFiber
  letI := Q.hermitianFiber
  exact ∀ q : U, V q.val →L[ℂ] V q.val

private def projectionLaws {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReductionDictionaries M V) (U : Opens M) (P : projectionType Q U) : Prop := by
  letI := Q.normedFiber
  letI := Q.hermitianFiber
  exact
    (∀ q v, P q (P q v) = P q v) ∧
    (∀ q v w, inner ℂ (P q v) w = inner ℂ v (P q w)) ∧
    ∀ q : U, Module.finrank ℂ (LinearMap.range (P q).toLinearMap) = 1

private def smoothReductionSection {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReductionDictionaries M V) (A : ChartedSpace (Model 4) M)
    (s : ∀ p, V p) : Prop := by
  letI := A
  letI := Q.normedFiber
  letI := Q.totalTopology
  letI := Q.fiberBundle
  exact ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
    (fun q => (⟨q,s q⟩ : TotalSpace SU2Model V))

private def projectionSmooth {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReductionDictionaries M V) (A : ChartedSpace (Model 4) M)
    (U : Opens M) (P : projectionType Q U) : Prop := by
  letI := A
  letI := Q.normedFiber
  letI := Q.totalTopology
  letI := Q.fiberBundle
  let inc : C(U,M) := ⟨Subtype.val, continuous_subtype_val⟩
  letI := FiberBundle.pullback (F := SU2Model) (E := V) inc
  let Y := TotalSpace SU2Model ((inc : U → M) *ᵖ V)
  exact ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model))
    ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
    (fun z : Y => (⟨z.proj, P z.proj z.snd⟩ : Y))

private def extension {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReductionDictionaries M V) (U : Opens M) (P : projectionType Q U)
    (s : ∀ p, V p) (q : M) : V q := by
  classical
  letI := Q.normedFiber
  exact if hq : q ∈ U then P ⟨q,hq⟩ (s q) else 0

private def projectionParallel {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReductionDictionaries M V) (A : ChartedSpace (Model 4) M)
    (D : reductionCov Q A) (U : Opens M) (P : projectionType Q U) : Prop :=
  ∀ (s : ∀ p, V p), smoothReductionSection Q A s → ∀ (q : U) (z : Model 4),
    reductionRead Q A D (extension Q U P s) q.val z = P q (reductionRead Q A D s q.val z)

private abbrev totalCharts {M : Type} [TopologicalSpace M] {V : M → Type u}
    [∀ p, TopologicalSpace (V p)] [TopologicalSpace (TotalSpace SU2Model V)]
    [FiberBundle SU2Model V] (A : ChartedSpace (Model 4) M) :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model V) := by
  letI := A
  infer_instance

private theorem smooth_total_identity {M : Type} [hTop : TopologicalSpace M] {V : M → Type u}
    [∀ p, TopologicalSpace (V p)] [TopologicalSpace (TotalSpace SU2Model V)]
    [FiberBundle SU2Model V] (A B : ChartedSpace (Model 4) M)
    (hAB : @ContMDiff ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop A
      (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop B ∞ id) :
    let X := TotalSpace SU2Model V
    let H := ModelProd (Model 4) SU2Model
    let I := (𝓡 4).prod 𝓘(ℝ,SU2Model)
    @ContMDiff ℝ _ (Model 4 × SU2Model) _ _ H _ I X _ (totalCharts A)
      (Model 4 × SU2Model) _ _ H _ I X _ (totalCharts B) ∞ id := by
  intro X H I x
  let Z := Model 4
  let F := SU2Model
  let W := Z × F
  have hAt := (@Bundle.contMDiffAt_totalSpace ∞ ℝ M F X V _ _ _ _ _
    Z _ _ Z _ (𝓡 4) W _ _ H _ I _ (totalCharts A) hTop A _ id x).mp
    (@contMDiffAt_id ℝ _ W _ _ H _ I X _ (totalCharts A) x ∞)
  refine (@Bundle.contMDiffAt_totalSpace ∞ ℝ M F X V _ _ _ _ _
    Z _ _ Z _ (𝓡 4) W _ _ H _ I _ (totalCharts A) hTop B _ id x).mpr ⟨?_, hAt.2⟩
  exact @ContMDiffAt.comp ℝ _ W _ _ H _ I X _
    Z _ _ Z _ (𝓡 4) M hTop Z _ _ Z _ (𝓡 4) M hTop (totalCharts A) A B
    (TotalSpace.proj : X → M) ∞ id x (hAB x.proj) hAt.1

private theorem smooth_literal_identity {M : Type} [hTop : TopologicalSpace M]
    (A B : ChartedSpace (Model 4) M)
    (e : @Diffeomorph ℝ _ (Model 4) _ _ (Model 4) _ _ (Model 4) _ (Model 4) _
      (𝓡 4) (𝓡 4) M hTop A M hTop B ∞)
    (he : @Diffeomorph.toEquiv ℝ _ (Model 4) _ _ (Model 4) _ _ (Model 4) _ (Model 4) _
      (𝓡 4) (𝓡 4) M hTop A M hTop B ∞ e = Equiv.refl M) :
    @ContMDiff ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop A
      (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop B ∞ id := by
  let Z := Model 4
  let I := 𝓡 4
  let e₀ := @Diffeomorph.toEquiv ℝ _ Z _ _ Z _ _ Z _ Z _ I I M hTop A M hTop B ∞ e
  have heId : (e₀ : M → M) = id :=
    congrArg (fun j : M ≃ M => (j : M → M)) he
  have h := @Diffeomorph.contMDiff_toFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I M hTop A M hTop B ∞ e
  change @ContMDiff ℝ _ Z _ _ Z _ I M hTop A Z _ _ Z _ I M hTop B ∞ e₀ at h
  rwa [heId] at h

private theorem restore_parallel_projection {M : Type} [hTop : TopologicalSpace M]
    {V V' : M → Type u} (hV : V' = V)
    (Q : ReductionDictionaries M V) (Q' : ReductionDictionaries M V') (hQ : HEq Q' Q)
    (A B : ChartedSpace (Model 4) M)
    (hA : letI := A; IsManifold (𝓡 4) ∞ M)
    (hB : letI := B; IsManifold (𝓡 4) ∞ M)
    (hAtlas : B.atlas = A.atlas) (D : reductionCov Q A) (D' : reductionCov Q' B)
    (hD : ∀ (s : ∀ p, V p) (q : M) (z : Model 4),
      HEq (reductionRead Q' B D' (fun p => cast (congrFun hV.symm p) (s p)) q z)
        (reductionRead Q A D s q
          ((@mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop B
            (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop A id q) z)))
    (U : Opens M) (P : projectionType Q U)
    (hLaws : projectionLaws Q U P) (hSmooth : projectionSmooth Q A U P)
    (hParallel : projectionParallel Q A D U P) :
    ∃ P' : projectionType Q' U, (∀ q : U, HEq (P' q) (P q)) ∧
      projectionLaws Q' U P' ∧ projectionSmooth Q' B U P' ∧
      projectionParallel Q' B D' U P' := by
  cases hV
  have h : Q' = Q := eq_of_heq hQ
  subst Q'
  letI := Q.normedFiber
  letI := Q.hermitianFiber
  letI := Q.realNormedFiber
  letI := Q.scalarTower
  letI := Q.totalTopology
  letI := Q.fiberBundle
  letI := Q.realVectorBundle
  let Z := Model 4
  let I := 𝓡 4
  let F := SU2Model
  let H := ModelProd Z F
  let W := Z × F
  let IX := I.prod 𝓘(ℝ,F)
  obtain ⟨eAB, heAB⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      M A B hA hAtlas
  obtain ⟨eBA, heBA⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      M B A hB hAtlas.symm
  have hAB := smooth_literal_identity A B eAB heAB
  have hBA := smooth_literal_identity B A eBA heBA
  have hTotalBA := smooth_total_identity (V := V) B A hBA
  let Aopen := @TopologicalSpace.Opens.instChartedSpace Z M _ hTop A U
  let Bopen := @TopologicalSpace.Opens.instChartedSpace Z M _ hTop B U
  obtain ⟨eOpenBA, heOpenBA, _⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      M A B U hA hB hAtlas
  obtain ⟨eOpenAB, heOpenAB, _⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      M B A U hB hA hAtlas.symm
  have hOpenBA := smooth_literal_identity Bopen Aopen eOpenBA heOpenBA
  have hOpenAB := smooth_literal_identity Aopen Bopen eOpenAB heOpenAB
  let inc : C(U,M) := ⟨Subtype.val, continuous_subtype_val⟩
  let VU := (inc : U → M) *ᵖ V
  letI := FiberBundle.pullback (F := F) (E := V) inc
  let Y := TotalSpace F VU
  let project (z : Y) : Y := ⟨z.proj, P z.proj z.snd⟩
  have hOpenTotalBA := smooth_total_identity (V := VU) Bopen Aopen hOpenBA
  have hOpenTotalAB := smooth_total_identity (V := VU) Aopen Bopen hOpenAB
  have hSmooth' : projectionSmooth Q B U P := by
    change @ContMDiff ℝ _ W _ _ H _ IX Y _ (totalCharts Aopen)
      W _ _ H _ IX Y _ (totalCharts Aopen) ∞ project at hSmooth
    change @ContMDiff ℝ _ W _ _ H _ IX Y _ (totalCharts Bopen)
      W _ _ H _ IX Y _ (totalCharts Bopen) ∞ project
    have hIntermediate := @ContMDiff.comp ℝ _ W _ _ H _ IX Y _ W _ _ H _ IX Y _
      W _ _ H _ IX Y _ (totalCharts Bopen) (totalCharts Aopen) (totalCharts Aopen)
      id ∞ project hSmooth hOpenTotalBA
    exact @ContMDiff.comp ℝ _ W _ _ H _ IX Y _ W _ _ H _ IX Y _
      W _ _ H _ IX Y _ (totalCharts Bopen) (totalCharts Aopen) (totalCharts Bopen)
      project ∞ id hOpenTotalAB hIntermediate
  refine ⟨P, fun _ => HEq.rfl, hLaws, hSmooth', ?_⟩
  intro s hs q z
  let X := TotalSpace F V
  let sectionMap (q : M) : X := ⟨q, s q⟩
  have hsA : smoothReductionSection Q A s := by
    change @ContMDiff ℝ _ Z _ _ Z _ I M hTop B
      W _ _ H _ IX X _ (totalCharts B) ∞ sectionMap at hs
    change @ContMDiff ℝ _ Z _ _ Z _ I M hTop A
      W _ _ H _ IX X _ (totalCharts A) ∞ sectionMap
    have hIntermediate := @ContMDiff.comp ℝ _ Z _ _ Z _ I M hTop Z _ _ Z _ I M hTop
      W _ _ H _ IX X _ A B (totalCharts B) id ∞ sectionMap hs hAB
    exact @ContMDiff.comp ℝ _ Z _ _ Z _ I M hTop W _ _ H _ IX X _
      W _ _ H _ IX X _ A (totalCharts B) (totalCharts A) sectionMap ∞ id hTotalBA hIntermediate
  let dId := @mfderiv ℝ _ Z _ _ Z _ I M hTop B Z _ _ Z _ I M hTop A id q.val
  have hL : reductionRead Q B D' (extension Q U P s) q.val z =
      reductionRead Q A D (extension Q U P s) q.val (dId z) :=
    eq_of_heq (hD (extension Q U P s) q.val z)
  have hR : reductionRead Q B D' s q.val z = reductionRead Q A D s q.val (dId z) :=
    eq_of_heq (hD s q.val z)
  rw [hL, hR]
  exact hParallel s hsA q (dId z)

/-- The projection defining the normal reduction remains parallel for the
given transported ambient connection. -/
theorem the_same_ambient_reference_keeps_the_native_parallel_normal_reduction :
    ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
      (D : ASDReference.AmbientConnection E) (D' : ASDReference.AmbientConnection E'),
      let M := Completion.Ambient d
      let A := G.ambientCharts
      let B := G'.ambientCharts
      let outer := Completion.outerEnd d
      let inner := Completion.innerEndMap d
      let oldBundle := @FramedSU2BundleData.bundle M _ A outer inner E
      let newBundle := @FramedSU2BundleData.bundle M _ B outer inner E'
      let evalCov {J : Completion.Geometry d} (F : FramedSU2Bundle.{u} d J)
          (C : ASDReference.AmbientConnection F) (s : ∀ p, F.AmbientFiber p)
          (p : M) (z : Model 4) : F.AmbientFiber p :=
        letI := J.ambientCharts
        C s p z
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
        (∀ (s : ∀ p, E.AmbientFiber p) (q : M) (z : Model 4),
          let s' := fun p => cast (congrFun hF.symm p) (s p)
          HEq (evalCov E' D' s' q z)
            (evalCov E D s q ((@mfderiv ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) M _ B
              (Model 4) _ _ (Model 4) _ (𝓡 4) M _ A id q) z))) →
        ∀ (R : ASDReference.NormalReduction E),
          ASDReference.ParallelReduction E R D →
          ∃ (R' : ASDReference.NormalReduction E') (hN : R'.neighborhood = R.neighborhood),
            (∀ q : R'.neighborhood,
              HEq (R'.projection q)
                (R.projection ⟨q.val, Eq.mp
                  (congrArg (fun U : TopologicalSpace.Opens M => q.val ∈ U) hN) q.property⟩)) ∧
            ASDReference.ParallelReduction E' R' D' := by
  intro K d G G' E E' D D' M A B outer inner oldBundle newBundle evalCov
    hF hAtlas hN hH hR hS hT hFB hVB hD R hParallel
  let Q := framedDictionaries E
  let Q' := framedDictionaries E'
  have hQ : HEq Q' Q :=
    same_reduction_dictionaries hF Q Q' hN hH hR hS hT hFB hVB
  obtain ⟨P', hP', ⟨hIdempotent, hHermitian, hRank⟩, hSmooth, hParallel'⟩ :=
    restore_parallel_projection hF Q Q' hQ A B G.ambientManifold G'.ambientManifold hAtlas
      D D' hD R.neighborhood R.projection ⟨R.idempotent, R.hermitian, R.rank_one⟩
      R.smooth hParallel
  let R' : ASDReference.NormalReduction E' :=
    { neighborhood := R.neighborhood
      contains_surface := R.contains_surface
      projection := P'
      idempotent := hIdempotent
      hermitian := hHermitian
      rank_one := hRank
      smooth := hSmooth }
  exact ⟨R', rfl, hP', hParallel'⟩

#print axioms the_same_ambient_reference_keeps_the_native_parallel_normal_reduction
end KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientReferenceKeepsItsActualParallelNormalReduction
