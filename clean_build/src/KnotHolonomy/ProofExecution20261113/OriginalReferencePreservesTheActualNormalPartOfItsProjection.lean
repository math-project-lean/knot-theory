import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDProjectionRepairsItsSameReferenceConnection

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

namespace KnotHolonomy.ProofExecution20261113.OriginalReferencePreservesTheActualNormalPartOfItsProjection
universe u

def ExpectedOriginalReferencePreservesTheActualNormalPartOfItsProjection : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let R := S.normalReduction
    let Aref := S.reference.val.val
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    ∀ (N : TopologicalSpace.Opens (Completion.Ambient disk)),
      Set.range (Completion.surfaceMap disk) ⊆ N →
      ∀ hN : (N : Set (Completion.Ambient disk)) ⊆ R.neighborhood,
      ∀ (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
        (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ]
          (E.Fiber q →L[ℂ] E.Fiber q)),
      (∀ (s : ASDAdjoint.OriginalSection E), ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => P q (s q))) →
      (∀ (s : ASDAdjoint.OriginalSection E), ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, Aref (fun p => P p (s p)) q v - P q (Aref s q v) = X q v (s q)) →
      (∀ (q : ASDGeometry.Complement G) (hq : q.val ∈ N) (w : E.Fiber q),
        P q w = R.projection ⟨q.val,hN hq⟩ w) →
      ∀ (q : ASDGeometry.Complement G), q.val ∈ N →
        ∀ v : TangentSpace (𝓡 4) q, X q v = 0


open scoped Bundle

open private globalize_section_germ
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

open private originalFiberSmooth smoothOriginalSection_surjective_at
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

/-- On the same open normal neighborhood the original reference derivative
preserves the original projection, hence its tested commutator vanishes. -/
theorem the_original_reference_preserves_the_actual_normal_part_of_its_projection :
    ExpectedOriginalReferencePreservesTheActualNormalPartOfItsProjection.{u} := by
  unfold ExpectedOriginalReferencePreservesTheActualNormalPartOfItsProjection
  intro K disk ν omega S G E R Aref
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ := originalFiberSmooth E
  classical
  intro hGeom N _ hN P X hPSmooth hDiff hReadP q hq v
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q w
  let ps : ASDAdjoint.OriginalSection E := fun x => P x (s x)
  have hps : ASDAdjoint.SmoothOriginalSection E ps := hPSmooth s hs
  let M := Completion.Ambient disk
  let O := G.complementOpen
  let extend (f : ASDAdjoint.OriginalSection E) (x : M) : E.AmbientFiber x :=
    if hx : x ∈ O then f ⟨x,hx⟩ else 0
  have extend_value (f : ASDAdjoint.OriginalSection E) (x : ASDGeometry.Complement G) :
      extend f x.val = f x := by
    exact dite_eq_left x.property
  have ambient_germ (f : ASDAdjoint.OriginalSection E) (hf : ASDAdjoint.SmoothOriginalSection E f) :
      ∃ σ : ∀ x : M, E.AmbientFiber x, ASDReference.SmoothAmbientSection E σ ∧
        ∀ᶠ x in 𝓝 q.val, σ x = extend f x := by
    have hl : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, extend f x⟩ : TotalSpace SU2Model E.AmbientFiber)) O := by
      intro x hx
      let y : ASDGeometry.Complement G := ⟨x,hx⟩
      let e := trivializationAt SU2Model E.AmbientFiber x
      let ePull := trivializationAt SU2Model E.Fiber y
      have hBase : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
      have hPull : y ∈ ePull.baseSet := mem_baseSet_trivializationAt _ _ y
      apply ContMDiffAt.contMDiffWithinAt
      apply (e.contMDiffAt_section_iff (IB := 𝓡 4) hBase).mpr
      apply (contMDiffAt_subtype_iff (U := O) (x := y)).mp
      have hRead := (ePull.contMDiffAt_section_iff (IB := 𝓡 4) hPull).mp (hf y)
      apply hRead.congr_of_eventuallyEq
      apply Filter.Eventually.of_forall
      intro p
      change (e ⟨p.val, extend f p.val⟩).2 = (e ⟨p.val, f p⟩).2
      rw [extend_value]
    exact globalize_section_germ (F := SU2Model) (E := E.AmbientFiber)
      O O.isOpen (extend f) hl q.val q.property
  obtain ⟨σ, hσ, hσGerm⟩ := ambient_germ s hs
  obtain ⟨τ, hτ, hτGerm⟩ := ambient_germ ps hps
  have restrict_germ (f : ASDAdjoint.OriginalSection E) (r : ∀ x : M, E.AmbientFiber x)
      (h : ∀ᶠ x in 𝓝 q.val, r x = extend f x) :
      ∀ᶠ x : ASDGeometry.Complement G in 𝓝 q, r x.val = f x := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with x hx
    exact hx.trans (extend_value f x)
  have original_locality (f f' : ASDAdjoint.OriginalSection E)
      (hf : ASDAdjoint.SmoothOriginalSection E f')
      (hGerm : ∀ᶠ x in 𝓝 q, f x = f' x) : Aref f q = Aref f' q := by
    have hDf' := (hf q).mdifferentiableAt (by simp)
    have hDf : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, f x⟩ : TotalSpace SU2Model E.Fiber)) q := by
      apply hDf'.congr_of_eventuallyEq
      filter_upwards [hGerm] with x hx
      rw [hx]
    exact Aref.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hDf hDf' Filter.univ_mem hGerm
  have hsLoc := original_locality (fun x => σ x.val) s hs (restrict_germ s σ hσGerm)
  have hpsLoc := original_locality (fun x => τ x.val) ps hps (restrict_germ ps τ hτGerm)
  have hAmbientGerm :
      ∀ᶠ x in 𝓝 q.val, ASDReference.projectedSection E R σ x = τ x := by
    filter_upwards [O.isOpen.mem_nhds q.property, N.isOpen.mem_nhds hq, hσGerm, hτGerm]
      with x hxO hxN hσx hτx
    let p : ASDGeometry.Complement G := ⟨x,hxO⟩
    have hR : x ∈ R.neighborhood := hN hxN
    rw [ASDReference.projectedSection, dite_eq_left hR, hσx, hτx]
    change R.projection ⟨x,hR⟩ (extend s p.val) = extend ps p.val
    rw [extend_value, extend_value]
    exact (hReadP p hxN (s p)).symm
  let Abar := S.ambientReference
  have hτD := (hτ q.val).mdifferentiableAt (by simp)
  have hProjD : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun x => (⟨x, ASDReference.projectedSection E R σ x⟩ :
        TotalSpace SU2Model E.AmbientFiber)) q.val := by
    apply hτD.congr_of_eventuallyEq
    filter_upwards [hAmbientGerm] with x hx
    rw [hx]
  have hAmbientLocal :
      Abar (ASDReference.projectedSection E R σ) q.val = Abar τ q.val :=
    Abar.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hProjD hτD Filter.univ_mem hAmbientGerm
  have hqR : q.val ∈ R.neighborhood := hN hq
  let r : R.neighborhood := ⟨q.val,hqR⟩
  let dv := mfderiv (𝓡 4) (𝓡 4)
    (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) q v
  let angular := omega * S.angularForm q v
  have hParallel := ASDSetup.Raw.GeometryConditions.parallelReduction hGeom
  unfold ASDReference.ParallelReduction at hParallel
  have hAbar : Abar τ q.val dv = R.projection r (Abar σ q.val dv) :=
    (DFunLike.congr_fun hAmbientLocal dv).symm.trans (hParallel σ hσ r dv)
  have hValue : τ q.val = R.projection r (σ q.val) := by
    simpa only [ASDReference.projectedSection, dite_eq_left hqR] using hAmbientGerm.self_of_nhds.symm
  have hNormal (s₀ : ∀ x : M, E.AmbientFiber x) (hs₀ : ASDReference.SmoothAmbientSection E s₀) :
      Aref (fun p => s₀ p.val) q v =
        Abar s₀ q.val dv - angular • ASDReference.residueAction E R r (s₀ q.val) := by
    have hEquation := ASDSetup.Raw.GeometryConditions.normalReference hGeom
    unfold ASDReference.NormalReferenceEquation at hEquation
    have hAt := hEquation s₀ hs₀ q v
    have hqS : q.val ∈ S.normalReduction.neighborhood := hqR
    rw [dite_eq_left hqS] at hAt
    exact hAt
  have hResidue (x : E.AmbientFiber q.val) :
      R.projection r (ASDReference.residueAction E R r x) =
        ASDReference.residueAction E R r (R.projection r x) := by
    simp only [ASDReference.residueAction, map_smul, map_sub]
    rfl
  have hRealScale (x : E.AmbientFiber q.val) :
      R.projection r (angular • x) = angular • R.projection r x :=
    ((R.projection r).restrictScalars ℝ).map_smul angular x
  have hPreserve : Aref ps q v = P q (Aref s q v) := by
    rw [← DFunLike.congr_fun hpsLoc v, ← DFunLike.congr_fun hsLoc v,
      hNormal τ hτ, hNormal σ hσ, hAbar, hReadP q hq, map_sub, hRealScale, hValue, hResidue]
  have hRead := hDiff s hs q v
  change Aref ps q v - P q (Aref s q v) = X q v (s q) at hRead
  change X q v w = 0
  rw [← hsq, ← hRead, hPreserve, sub_self]


end KnotHolonomy.ProofExecution20261113.OriginalReferencePreservesTheActualNormalPartOfItsProjection
