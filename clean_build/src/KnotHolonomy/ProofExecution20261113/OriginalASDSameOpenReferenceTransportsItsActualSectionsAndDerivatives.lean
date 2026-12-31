import KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceKeepsItsActualBoundaryConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 9000000
set_option linter.style.haveILetI false
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Bundle Topology
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceTransportsItsActualSectionsAndDerivatives

universe u

open private SectionDictionaries SectionDictionaries.mk SectionDictionaries.normedFiber
  SectionDictionaries.totalTopology SectionDictionaries.fiberBundle
  smoothPullbackSection smooth_section_through_identity from
  KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceKeepsItsActualBoundaryConnections

private structure HermitianData (M : Type) (V : M → Type u) where
  [normedFiber : ∀ q, NormedAddCommGroup (V q)]
  [hermitianFiber : ∀ q, InnerProductSpace ℂ (V q)]

/-- Eliminate the two dependent dictionary equalities before the point is chosen.
The coordinate changes of the underlying manifold do not occur in this step. -/
private theorem actual_ambient_isometry
    {M : Type} {V V' : M → Type u}
    (Q : HermitianData M V) (Q' : HermitianData M V')
    (hV : V' = V)
    (hN : HEq Q'.normedFiber Q.normedFiber)
    (hH : HEq Q'.hermitianFiber Q.hermitianFiber) :
    letI := Q.normedFiber
    letI := Q.hermitianFiber
    letI := Q'.normedFiber
    letI := Q'.hermitianFiber
    ∃ U : ∀ p : M, V' p ≃ₗᵢ[ℂ] V p,
      (∀ (p : M) (v : V' p), U p v = cast (congrFun hV p) v) ∧
      (∀ (p : M) (v : V p), (U p).symm v = cast (congrFun hV.symm p) v) := by
  cases hV
  cases Q
  rename_i n h
  cases Q'
  rename_i n' h'
  cases hN
  cases hH
  let _ := n
  let _ := h
  exact ⟨fun p => LinearIsometryEquiv.refl ℂ (V p), fun _ _ => rfl, fun _ _ => rfl⟩

private theorem actual_fiber_isometry
    {K : Representative} {d : ImmersedDisk K} {G G' : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (hF : E'.AmbientFiber = E.AmbientFiber)
    (hN : HEq (FramedSU2Bundle.ambientNormedFiber E')
      (FramedSU2Bundle.ambientNormedFiber E))
    (hH : HEq (FramedSU2Bundle.ambientHermitianFiber E')
      (FramedSU2Bundle.ambientHermitianFiber E)) :
    ∃ U : ∀ q : ASDGeometry.Complement G', E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q,
      (∀ (q : ASDGeometry.Complement G') (v : E'.Fiber q),
        U q v = cast (congrFun hF q.val) v) ∧
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
        (U q).symm v = cast (congrFun hF.symm q.val) v) := by
  let Q : HermitianData (Completion.Ambient d) E.AmbientFiber :=
    { normedFiber := FramedSU2Bundle.ambientNormedFiber E
      hermitianFiber := FramedSU2Bundle.ambientHermitianFiber E }
  let Q' : HermitianData (Completion.Ambient d) E'.AmbientFiber :=
    { normedFiber := FramedSU2Bundle.ambientNormedFiber E'
      hermitianFiber := FramedSU2Bundle.ambientHermitianFiber E' }
  obtain ⟨T, ht, hi⟩ := actual_ambient_isometry Q Q' hF hN hH
  exact ⟨fun q => T q.val, fun q => ht q.val, fun q => hi q.val⟩

private theorem smooth_in_both_atlases
    {K : Representative} {d : ImmersedDisk K} (G G' : Completion.Geometry d)
    (hAtlas : G'.ambientCharts.atlas = G.ambientCharts.atlas) :
    let Z := Model 4
    let I := 𝓡 4
    let P := ASDGeometry.Complement G
    let AO := ASDGeometry.complementCharts G
    let BO := ASDGeometry.complementCharts G'
    (@ContMDiff ℝ _ Z _ _ Z _ I P _ AO Z _ _ Z _ I P _ BO ∞ id) ∧
    (@ContMDiff ℝ _ Z _ _ Z _ I P _ BO Z _ _ Z _ I P _ AO ∞ id) := by
  intro Z I P AO BO
  let M := Completion.Ambient d
  let A := G.ambientCharts
  let B := G'.ambientCharts
  obtain ⟨e, he, _⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
      M A B G.complementOpen G.ambientManifold G'.ambientManifold hAtlas
  constructor
  · have h := @Diffeomorph.contMDiff_invFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I P _ BO P _ AO ∞ e
    rw [he] at h
    exact h
  · have h := @Diffeomorph.contMDiff_toFun ℝ _ Z _ _ Z _ _ Z _ Z _ I I P _ BO P _ AO ∞ e
    rw [he] at h
    exact h

private theorem section_round_trip
    {K : Representative} {d : ImmersedDisk K} {G G' : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (hF : E'.AmbientFiber = E.AmbientFiber) :
    let push : ASDConfiguration.Section E' → ASDConfiguration.Section E :=
      fun s' p => cast (congrFun hF p.val) (s' p)
    let pull : ASDConfiguration.Section E → ASDConfiguration.Section E' :=
      fun s p => cast (congrFun hF.symm p.val) (s p)
    Function.LeftInverse pull push ∧ Function.RightInverse pull push := by
  intro push pull
  constructor
  · intro s'
    funext p
    change cast (congrFun hF.symm p.val) (cast (congrFun hF p.val) (s' p)) = s' p
    simp
  · intro s
    funext p
    change cast (congrFun hF p.val) (cast (congrFun hF.symm p.val) (s p)) = s p
    simp

/-- Use the actual inclusion and the original trivializations on the pullback.
The inverse identity changes the base of each coordinate read. -/
private theorem actual_section_smoothness
    {K : Representative} {d : ImmersedDisk K} {G G' : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
    (hF : E'.AmbientFiber = E.AmbientFiber)
    (hAtlas : G'.ambientCharts.atlas = G.ambientCharts.atlas)
    (Q : SectionDictionaries (Completion.Ambient d) E.AmbientFiber)
    (Q' : SectionDictionaries (Completion.Ambient d) E'.AmbientFiber)
    (hN : HEq (SectionDictionaries.normedFiber Q') (SectionDictionaries.normedFiber Q))
    (hT : HEq (SectionDictionaries.totalTopology Q') (SectionDictionaries.totalTopology Q))
    (hFB : HEq (SectionDictionaries.fiberBundle Q') (SectionDictionaries.fiberBundle Q)) :
    let inc := FramedLine.complementInclusion G
    let AO := ASDGeometry.complementCharts G
    let BO := ASDGeometry.complementCharts G'
    ∀ (s' : ASDConfiguration.Section E'),
      smoothPullbackSection inc Q' BO s' ↔
      smoothPullbackSection inc Q AO (fun p => cast (congrFun hF p.val) (s' p)) := by
  intro inc AO BO s'
  obtain ⟨hAB, hBA⟩ := smooth_in_both_atlases G G' hAtlas
  constructor
  · exact smooth_section_through_identity inc Q Q' hF hN hT hFB AO BO hAB s'
  · intro hs
    let s : ASDConfiguration.Section E := fun p => cast (congrFun hF p.val) (s' p)
    let t : ASDConfiguration.Section E' := fun p => cast (congrFun hF.symm p.val) (s p)
    have ht : smoothPullbackSection inc Q' BO t :=
      smooth_section_through_identity inc Q' Q hF.symm hN.symm hT.symm hFB.symm BO AO hBA s hs
    have ht' : t = s' := (section_round_trip E E' hF).1 s'
    rw [ht'] at ht
    exact ht

/-- Smoothness of one differentiated section uses smoothness of the actual
reference connection, without replacing it by a sectionwise linear operator. -/
private theorem smooth_along_field
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (s : ASDConfiguration.Section E)
    (Y : ASDConfiguration.VectorField (G := G))
    (hs : ASDConfiguration.SmoothSection E s)
    (hY : ASDConfiguration.SmoothVectorField Y) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDConfiguration.SmoothSection E (fun p => Aref.val.val s p (Y p)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let P := ASDGeometry.Complement G
  have hSection : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun p : P => (⟨p,s p⟩ : TotalSpace SU2Model E.Fiber)) := hs
  have hOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ((∞ : ℕ∞ω) + 1)
      (fun p : P => (⟨p,s p⟩ : TotalSpace SU2Model E.Fiber)) univ := by
    simpa using hSection.contMDiffOn
  have hCov := Aref.val.property.contMDiff.contMDiff (σ := s) hOn
  intro p
  exact ((hCov p (mem_univ p)).contMDiffAt univ_mem).clm_bundle_apply (hY p)

/-- First and iterated covariant derivatives use the very same transport of
sections. No differentiability assumption on the test section is needed. -/
theorem the_same_open_reference_transports_its_actual_sections_and_derivatives :
    ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
      (Aref : ASDConfiguration.SmoothSU2Connection E)
      (Aref' : ASDConfiguration.SmoothSU2Connection E'),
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
      let D := fun q : P' =>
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
        HEq (@NativeSU2Bundle.complexVectorBundle M _ B newBundle)
          (@NativeSU2Bundle.complexVectorBundle M _ A oldBundle) →
        HEq (@NativeSU2Bundle.realVectorBundle M _ B newBundle)
          (@NativeSU2Bundle.realVectorBundle M _ A oldBundle) →
        (∀ (s : ASDConfiguration.Section E) (q : P') (z : Z),
          let s' : ASDConfiguration.Section E' := fun p => cast (congrFun hF.symm p.val) (s p)
          HEq (evalComp E' Aref' s' q z) (evalComp E Aref s q (D q z))) →
        let push : ASDConfiguration.Section E' → ASDConfiguration.Section E :=
          fun s' p => cast (congrFun hF p.val) (s' p)
        let pull : ASDConfiguration.Section E → ASDConfiguration.Section E' :=
          fun s p => cast (congrFun hF.symm p.val) (s p)
        ∃ U : ∀ q : P', E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q,
          (∀ (q : P') (v : E'.Fiber q), U q v = cast (congrFun hF q.val) v) ∧
          (∀ (q : P) (v : E.Fiber q), (U q).symm v = cast (congrFun hF.symm q.val) v) ∧
          Function.LeftInverse pull push ∧ Function.RightInverse pull push ∧
          (∀ s' : ASDConfiguration.Section E',
            ASDConfiguration.SmoothSection E' s' ↔ ASDConfiguration.SmoothSection E (push s')) ∧
          (∀ (s' : ASDConfiguration.Section E') (q : P') (z : Z),
            U q (evalComp E' Aref' s' q z) = evalComp E Aref (push s') q (D q z)) ∧
          (∀ (s' t' : ASDConfiguration.Section E') (q : P') (z w : Z),
            E'.Hermitian q (evalComp E' Aref' s' q z) (evalComp E' Aref' t' q w) =
            E.Hermitian q (evalComp E Aref (push s') q (D q z))
              (evalComp E Aref (push t') q (D q w))) ∧
          (∀ (s' : ASDConfiguration.Section E')
            (Y' : ASDConfiguration.VectorField (G := G'))
            (Y : ASDConfiguration.VectorField (G := G)),
            (∀ p : P', D p (Y' p) = Y p) →
            push (fun p => evalComp E' Aref' s' p (Y' p)) =
              fun p => evalComp E Aref (push s') p (Y p)) ∧
          (∀ (s' : ASDConfiguration.Section E')
            (Y' : ASDConfiguration.VectorField (G := G'))
            (Y : ASDConfiguration.VectorField (G := G)),
            (∀ p : P', D p (Y' p) = Y p) →
            ASDConfiguration.SmoothSection E' s' →
            ASDConfiguration.SmoothVectorField Y' →
            ASDConfiguration.SmoothSection E (fun p => evalComp E Aref (push s') p (Y p))) ∧
          ∀ (s' : ASDConfiguration.Section E')
            (Y' : ASDConfiguration.VectorField (G := G'))
            (Y : ASDConfiguration.VectorField (G := G)),
            (∀ p : P', D p (Y' p) = Y p) →
            ∀ (q : P') (z : Z),
              U q (evalComp E' Aref' (fun p => evalComp E' Aref' s' p (Y' p)) q z) =
                evalComp E Aref (fun p => evalComp E Aref (push s') p (Y p)) q (D q z) := by
  intro K d G G' E E' Aref Aref' M A B outer inner oldBundle newBundle evalComp Z P P' D
    hF hAtlas hNorm hHermitian _hReal _hTower hTop hFB _hComplexVector _hRealVector hOpen push pull
  obtain ⟨U, hU, hInv⟩ := actual_fiber_isometry E E' hF hNorm hHermitian
  obtain ⟨hLeft, hRight⟩ := section_round_trip E E' hF
  let Q : SectionDictionaries M E.AmbientFiber :=
    @SectionDictionaries.mk M _ E.AmbientFiber
      (@NativeSU2Bundle.normedFiber M _ A oldBundle)
      (@NativeSU2Bundle.totalTopology M _ A oldBundle)
      (@NativeSU2Bundle.fiberBundle M _ A oldBundle)
  let Q' : SectionDictionaries M E'.AmbientFiber :=
    @SectionDictionaries.mk M _ E'.AmbientFiber
      (@NativeSU2Bundle.normedFiber M _ B newBundle)
      (@NativeSU2Bundle.totalTopology M _ B newBundle)
      (@NativeSU2Bundle.fiberBundle M _ B newBundle)
  have hSmooth (s' : ASDConfiguration.Section E') :
      ASDConfiguration.SmoothSection E' s' ↔ ASDConfiguration.SmoothSection E (push s') :=
    actual_section_smoothness E E' hF hAtlas Q Q' hNorm hTop hFB s'
  have hFirst (s' : ASDConfiguration.Section E') (q : P') (z : Z) :
      U q (evalComp E' Aref' s' q z) = evalComp E Aref (push s') q (D q z) := by
    have h := hOpen (push s') q z
    change HEq (evalComp E' Aref' (pull (push s')) q z)
      (evalComp E Aref (push s') q (D q z)) at h
    have ht : pull (push s') = s' := hLeft s'
    rw [ht] at h
    rw [hU]
    exact eq_of_heq ((cast_heq (congrFun hF q.val) (evalComp E' Aref' s' q z)).trans h)
  have hPair (s' t' : ASDConfiguration.Section E') (q : P') (z w : Z) :
      E'.Hermitian q (evalComp E' Aref' s' q z) (evalComp E' Aref' t' q w) =
      E.Hermitian q (evalComp E Aref (push s') q (D q z))
        (evalComp E Aref (push t') q (D q w)) := by
    have hs := hFirst s' q z
    have ht := hFirst t' q w
    rw [← hs, ← ht]
    exact ((U q).inner_map_map (evalComp E' Aref' s' q z)
      (evalComp E' Aref' t' q w)).symm
  have hAlong (s' : ASDConfiguration.Section E')
      (Y' : ASDConfiguration.VectorField (G := G'))
      (Y : ASDConfiguration.VectorField (G := G))
      (hY : ∀ p : P', D p (Y' p) = Y p) :
      push (fun p => evalComp E' Aref' s' p (Y' p)) =
        fun p => evalComp E Aref (push s') p (Y p) := by
    funext p
    have h := hFirst s' p (Y' p)
    rw [hU, hY] at h
    exact h
  have hSmoothAlong (s' : ASDConfiguration.Section E')
      (Y' : ASDConfiguration.VectorField (G := G'))
      (Y : ASDConfiguration.VectorField (G := G))
      (hY : ∀ p : P', D p (Y' p) = Y p)
      (hs' : ASDConfiguration.SmoothSection E' s')
      (hY' : ASDConfiguration.SmoothVectorField Y') :
      ASDConfiguration.SmoothSection E (fun p => evalComp E Aref (push s') p (Y p)) := by
    rw [← hAlong s' Y' Y hY]
    exact (hSmooth _).mp (smooth_along_field E' Aref' s' Y' hs' hY')
  refine ⟨U, hU, hInv, hLeft, hRight, hSmooth, hFirst, hPair, hAlong, hSmoothAlong, ?_⟩
  intro s' Y' Y hY q z
  have h := hFirst (fun p => evalComp E' Aref' s' p (Y' p)) q z
  rw [hAlong s' Y' Y hY] at h
  exact h

private theorem checkedExpected :
  ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
      (E : FramedSU2Bundle.{u} d G) (E' : FramedSU2Bundle.{u} d G')
      (Aref : ASDConfiguration.SmoothSU2Connection E)
      (Aref' : ASDConfiguration.SmoothSU2Connection E'),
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
      let D := fun q : P' =>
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
        HEq (@NativeSU2Bundle.complexVectorBundle M _ B newBundle)
          (@NativeSU2Bundle.complexVectorBundle M _ A oldBundle) →
        HEq (@NativeSU2Bundle.realVectorBundle M _ B newBundle)
          (@NativeSU2Bundle.realVectorBundle M _ A oldBundle) →
        (∀ (s : ASDConfiguration.Section E) (q : P') (z : Z),
          let s' : ASDConfiguration.Section E' := fun p => cast (congrFun hF.symm p.val) (s p)
          HEq (evalComp E' Aref' s' q z) (evalComp E Aref s q (D q z))) →
        let push : ASDConfiguration.Section E' → ASDConfiguration.Section E :=
          fun s' p => cast (congrFun hF p.val) (s' p)
        let pull : ASDConfiguration.Section E → ASDConfiguration.Section E' :=
          fun s p => cast (congrFun hF.symm p.val) (s p)
        ∃ U : ∀ q : P', E'.Fiber q ≃ₗᵢ[ℂ] E.Fiber q,
          (∀ (q : P') (v : E'.Fiber q), U q v = cast (congrFun hF q.val) v) ∧
          (∀ (q : P) (v : E.Fiber q), (U q).symm v = cast (congrFun hF.symm q.val) v) ∧
          Function.LeftInverse pull push ∧ Function.RightInverse pull push ∧
          (∀ s' : ASDConfiguration.Section E',
            ASDConfiguration.SmoothSection E' s' ↔ ASDConfiguration.SmoothSection E (push s')) ∧
          (∀ (s' : ASDConfiguration.Section E') (q : P') (z : Z),
            U q (evalComp E' Aref' s' q z) = evalComp E Aref (push s') q (D q z)) ∧
          (∀ (s' t' : ASDConfiguration.Section E') (q : P') (z w : Z),
            E'.Hermitian q (evalComp E' Aref' s' q z) (evalComp E' Aref' t' q w) =
            E.Hermitian q (evalComp E Aref (push s') q (D q z))
              (evalComp E Aref (push t') q (D q w))) ∧
          (∀ (s' : ASDConfiguration.Section E')
            (Y' : ASDConfiguration.VectorField (G := G'))
            (Y : ASDConfiguration.VectorField (G := G)),
            (∀ p : P', D p (Y' p) = Y p) →
            push (fun p => evalComp E' Aref' s' p (Y' p)) =
              fun p => evalComp E Aref (push s') p (Y p)) ∧
          (∀ (s' : ASDConfiguration.Section E')
            (Y' : ASDConfiguration.VectorField (G := G'))
            (Y : ASDConfiguration.VectorField (G := G)),
            (∀ p : P', D p (Y' p) = Y p) →
            ASDConfiguration.SmoothSection E' s' →
            ASDConfiguration.SmoothVectorField Y' →
            ASDConfiguration.SmoothSection E (fun p => evalComp E Aref (push s') p (Y p))) ∧
          ∀ (s' : ASDConfiguration.Section E')
            (Y' : ASDConfiguration.VectorField (G := G'))
            (Y : ASDConfiguration.VectorField (G := G)),
            (∀ p : P', D p (Y' p) = Y p) →
            ∀ (q : P') (z : Z),
              U q (evalComp E' Aref' (fun p => evalComp E' Aref' s' p (Y' p)) q z) =
                evalComp E Aref (fun p => evalComp E Aref (push s') p (Y p)) q (D q z) := the_same_open_reference_transports_its_actual_sections_and_derivatives.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASDSameOpenReferenceTransportsItsActualSectionsAndDerivatives
