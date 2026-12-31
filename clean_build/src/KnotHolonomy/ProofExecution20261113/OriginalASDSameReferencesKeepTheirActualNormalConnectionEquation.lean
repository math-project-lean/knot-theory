import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientReferenceKeepsItsActualParallelNormalReduction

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
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameReferencesKeepTheirActualNormalConnectionEquation
universe u

open private ReductionDictionaries framedDictionaries same_reduction_dictionaries
  ReductionDictionaries.normedFiber ReductionDictionaries.hermitianFiber ReductionDictionaries.realNormedFiber
  ReductionDictionaries.totalTopology ReductionDictionaries.fiberBundle
  projectionType smoothReductionSection totalCharts smooth_total_identity
  from KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientReferenceKeepsItsActualParallelNormalReduction

private theorem restore_smooth_ambient_section {M : Type} [hTop : TopologicalSpace M]
    {V V' : M → Type u} (hV : V' = V)
    (Q : ReductionDictionaries M V) (Q' : ReductionDictionaries M V') (hQ : HEq Q' Q)
    (A B : ChartedSpace (Model 4) M)
    (hAB : @ContMDiff ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop A
      (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop B ∞ id)
    (hBA : @ContMDiff ℝ _ (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop B
      (Model 4) _ _ (Model 4) _ (𝓡 4) M hTop A ∞ id)
    (s' : ∀ q, V' q) (hs' : smoothReductionSection Q' B s') :
    smoothReductionSection Q A (fun q => cast (congrFun hV q) (s' q)) := by
  cases hV
  have h : Q' = Q := eq_of_heq hQ
  subst Q'
  letI := ReductionDictionaries.normedFiber Q
  letI := ReductionDictionaries.totalTopology Q
  letI := ReductionDictionaries.fiberBundle Q
  let Z := Model 4
  let I := 𝓡 4
  let X := TotalSpace SU2Model V
  let H := ModelProd Z SU2Model
  let W := Z × SU2Model
  let IX := I.prod 𝓘(ℝ,SU2Model)
  let sectionMap (p : M) : X := ⟨p,s' p⟩
  have hTotal := smooth_total_identity (V := V) B A hBA
  change @ContMDiff ℝ _ Z _ _ Z _ I M hTop B W _ _ H _ IX X _ (totalCharts B) ∞ sectionMap at hs'
  change @ContMDiff ℝ _ Z _ _ Z _ I M hTop A W _ _ H _ IX X _ (totalCharts A) ∞ sectionMap
  have h := @ContMDiff.comp ℝ _ Z _ _ Z _ I M hTop Z _ _ Z _ I M hTop
    W _ _ H _ IX X _ A B (totalCharts B) id ∞ sectionMap hs' hAB
  exact @ContMDiff.comp ℝ _ Z _ _ Z _ I M hTop W _ _ H _ IX X _
    W _ _ H _ IX X _ A (totalCharts B) (totalCharts A) sectionMap ∞ id hTotal h

private def projectionAt {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReductionDictionaries M V) (U : Opens M) (P : projectionType Q U) (q : U) :
    letI := ReductionDictionaries.normedFiber Q
    letI := ReductionDictionaries.hermitianFiber Q
    V q.val →L[ℂ] V q.val := by
  letI := ReductionDictionaries.normedFiber Q
  letI := ReductionDictionaries.hermitianFiber Q
  exact (show ∀ x : U, V x.val →L[ℂ] V x.val from P) q

/-- The right side of the original normal connection equation over the fixed
physical fiber, including its actual zero branch outside the neighborhood. -/
private def correctedValue {M : Type} [TopologicalSpace M] {V : M → Type u}
    (Q : ReductionDictionaries M V) (U : Opens M) (P : projectionType Q U)
    (q : M) (scale : ℝ) (base s : V q) : V q := by
  classical
  letI := ReductionDictionaries.normedFiber Q
  letI := ReductionDictionaries.hermitianFiber Q
  letI := ReductionDictionaries.realNormedFiber Q
  exact base - (if hq : q ∈ U then
    scale • (Complex.I • ((2 : ℂ) • projectionAt Q U P ⟨q,hq⟩ s - s)) else 0)

private theorem same_corrected_value {M : Type} [TopologicalSpace M]
    {V V' : M → Type u} (hV : V' = V)
    (Q : ReductionDictionaries M V) (Q' : ReductionDictionaries M V') (hQ : HEq Q' Q)
    (U U' : Opens M) (hU : U' = U) (P : projectionType Q U) (P' : projectionType Q' U')
    (hP : ∀ q : U', HEq (projectionAt Q' U' P' q)
      (projectionAt Q U P ⟨q.val, Eq.mp (congrArg (fun O : Opens M => q.val ∈ O) hU) q.property⟩))
    (q : M) (scale : ℝ) (base : V q) (base' : V' q) (he : HEq base' base) (s : V q) :
    HEq (correctedValue Q' U' P' q scale base' (cast (congrFun hV.symm q) s))
      (correctedValue Q U P q scale base s) := by
  cases hV
  have h : Q' = Q := eq_of_heq hQ
  subst Q'
  cases hU
  have hProj : P' = P := by
    letI := ReductionDictionaries.normedFiber Q
    letI := ReductionDictionaries.hermitianFiber Q
    change (∀ p : U, V p.val →L[ℂ] V p.val) at P P'
    exact funext fun x => eq_of_heq (hP x)
  subst P'
  cases he
  rfl

theorem the_same_actual_references_keep_the_normal_connection_equation :
    ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
      (D : ASDReference.AmbientConnection E) (D' : ASDReference.AmbientConnection E')
      (Aref : ASDConfiguration.SmoothSU2Connection E)
      (Aref' : ASDConfiguration.SmoothSU2Connection E')
      (R : ASDReference.NormalReduction E) (R' : ASDReference.NormalReduction E')
      (omega : ℝ)
      (eta : ASDGeometry.Complement G → Model 4 →L[ℝ] ℝ)
      (eta' : ASDGeometry.Complement G' → Model 4 →L[ℝ] ℝ),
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
      let evalCov {J : Completion.Geometry d} (F : FramedSU2Bundle.{u} d J)
          (C : ASDReference.AmbientConnection F) (s : ∀ p, F.AmbientFiber p)
          (p : M) (z : Model 4) : F.AmbientFiber p :=
        letI := J.ambientCharts
        C s p z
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
        (∀ (s : ∀ p, E.AmbientFiber p) (q : M) (z : Z),
          let s' := fun p => cast (congrFun hF.symm p) (s p)
          HEq (evalCov E' D' s' q z)
            (evalCov E D s q ((@mfderiv ℝ _ Z _ _ Z _ (𝓡 4) M _ B
              Z _ _ Z _ (𝓡 4) M _ A id q) z))) →
        (∀ (s : ASDConfiguration.Section E) (q : P') (z : Z),
          let s' : ASDConfiguration.Section E' := fun p => cast (congrFun hF.symm p.val) (s p)
          HEq (evalComp E' Aref' s' q z) (evalComp E Aref s q (dId q z))) →
        (∀ q : P', eta' q = (eta q).comp (dId q)) →
        ∀ (hN : R'.neighborhood = R.neighborhood),
          (∀ q : R'.neighborhood,
            HEq (R'.projection q)
              (R.projection ⟨q.val, Eq.mp
                (congrArg (fun U : TopologicalSpace.Opens M => q.val ∈ U) hN) q.property⟩)) →
          ASDReference.NormalReferenceEquation E R omega eta D Aref →
          ASDReference.NormalReferenceEquation E' R' omega eta' D' Aref' := by
  classical
  intro K d G G' E E' D D' Aref Aref' R R' omega eta eta' M A B outer inner oldBundle newBundle
    evalComp evalCov Z P P' dId hF hAtlas hNorm hHerm hReal hTower hTopology hFiber hVec
    hAmbient hComp hEta hNeigh hProj hOld
  let I := 𝓡 4
  let Q := framedDictionaries E
  let Q' := framedDictionaries E'
  have hQ : HEq Q' Q :=
    same_reduction_dictionaries hF Q Q' hNorm hHerm hReal hTower hTopology hFiber hVec
  obtain ⟨e,he⟩ :=
    OriginalASDSameAtlasHasItsLiteralIdentityDiffeomorphism.the_same_smooth_atlas_has_the_literal_identity_as_a_diffeomorphism
      M A B G.ambientManifold hAtlas
  have hAB : @ContMDiff ℝ _ Z _ _ Z _ I M _ A Z _ _ Z _ I M _ B ∞ id := by
    have h := @Diffeomorph.contMDiff_toFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I M _ A M _ B ∞ e
    rw [he] at h
    exact h
  have hBA : @ContMDiff ℝ _ Z _ _ Z _ I M _ B Z _ _ Z _ I M _ A ∞ id := by
    have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I M _ A M _ B ∞ e
    rw [he] at h
    exact h
  obtain ⟨_, _, hIncl⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      M A B G.complementOpen G.ambientManifold G'.ambientManifold hAtlas
  let iA (q : P) :=
    @mfderiv ℝ _ Z _ _ Z _ I P (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G)
      Z _ _ Z _ I M _ A (Subtype.val : P → M) q
  let iB (q : P') :=
    @mfderiv ℝ _ Z _ _ Z _ I P' (ASDGeometry.complementTopology G') (ASDGeometry.complementCharts G')
      Z _ _ Z _ I M _ B (Subtype.val : P' → M) q
  let J (p : M) := @mfderiv ℝ _ Z _ _ Z _ I M _ B Z _ _ Z _ I M _ A (id : M → M) p
  have hInclude (q : P') : (iA q).comp (dId q) = (J q.val).comp (iB q) := hIncl q
  intro s' hs' q z
  let s (p : M) : E.AmbientFiber p := cast (congrFun hF p) (s' p)
  have hs : ASDReference.SmoothAmbientSection E s :=
    restore_smooth_ambient_section hF Q Q' hQ A B hAB hBA s' hs'
  have hCast (p : M) : cast (congrFun hF.symm p) (s p) = s' p := by
    simp only [s, cast_cast, cast_eq]
  have hCompEval :
      HEq (evalComp E' Aref' (fun p => s' p.val) q z)
        (evalComp E Aref (fun p => s p.val) q (dId q z)) := by
    have h := hComp (fun p => s p.val) q z
    change HEq (evalComp E' Aref' (fun p => cast (congrFun hF.symm p.val) (s p.val)) q z)
      (evalComp E Aref (fun p => s p.val) q (dId q z)) at h
    simpa only [hCast] using h
  have hIV : iA q (dId q z) = J q.val (iB q z) :=
    DFunLike.congr_fun (hInclude q) z
  have hAmbientEval :
      HEq (evalCov E' D' s' q.val (iB q z))
        (evalCov E D s q.val (iA q (dId q z))) := by
    have h := hAmbient s q.val (iB q z)
    change HEq (evalCov E' D' (fun p => cast (congrFun hF.symm p) (s p)) q.val (iB q z))
      (evalCov E D s q.val (J q.val (iB q z))) at h
    rw [← hIV] at h
    simpa only [hCast] using h
  have hRight := same_corrected_value hF Q Q' hQ R.neighborhood R'.neighborhood hNeigh
    R.projection R'.projection hProj q.val (omega * eta q (dId q z))
    (evalCov E D s q.val (iA q (dId q z))) (evalCov E' D' s' q.val (iB q z))
    hAmbientEval (s q.val)
  rw [hCast q.val] at hRight
  have hEtaEval : eta' q z = eta q (dId q z) := DFunLike.congr_fun (hEta q) z
  have hLeft :
      evalComp E Aref (fun p => s p.val) q (dId q z) =
        correctedValue Q R.neighborhood R.projection q.val (omega * eta q (dId q z))
          (evalCov E D s q.val (iA q (dId q z))) (s q.val) :=
    hOld s hs q (dId q z)
  change evalComp E' Aref' (fun p => s' p.val) q z =
    correctedValue Q' R'.neighborhood R'.projection q.val (omega * eta' q z)
      (evalCov E' D' s' q.val (iB q z)) (s' q.val)
  rw [hEtaEval]
  exact eq_of_heq (hCompEval.trans ((heq_of_eq hLeft).trans hRight.symm))

#print axioms the_same_actual_references_keep_the_normal_connection_equation

end KnotHolonomy.ProofExecution20261113.OriginalASDSameReferencesKeepTheirActualNormalConnectionEquation
