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
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCompatibleSplitHasItsActualFirstLineProjection
universe u

def ExpectedOriginalCompatibleSplitHasItsActualFirstLineProjection : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (L : FramedLine.{u} disk S.completion)
    (e : SplitBundleIso S.completion L S.bundle),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ (q : S.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
      e.val q.val (((e.val q.val).symm w).1, 0) = S.normalReduction.projection q w) →
    ∃ P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q,
      (∀ (q : ASDGeometry.Complement G) (w : E.Fiber q),
        P q w = e.val q.val (((e.val q.val).symm w).1, 0)) ∧
      (∀ q, (P q).adjoint = P q ∧ (P q).comp (P q) = P q) ∧
      (∀ q, Module.finrank ℂ (E.Fiber q) = 2 ∧ LinearMap.trace ℂ (E.Fiber q) (P q).toLinearMap = 1) ∧
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => P q (s q))) ∧
      (∀ (q : ASDGeometry.Complement G) (hq : q.val ∈ S.normalReduction.neighborhood) (w : E.Fiber q),
        P q w = S.normalReduction.projection ⟨q.val, hq⟩ w) ∧
      (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
        ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
          let q := ASDGeometry.endPoint G side p hp
          ∀ w : E.Fiber q,
            ASDReference.endCoefficient E side q (P q w) =
              WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then ASDReference.endCoefficient E side q w 0 else 0))


open scoped Bundle InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

/-- Conjugate the canonical first-summand projection by the given compatible split. -/
theorem the_same_original_compatible_split_has_its_actual_first_line_projection :
    ExpectedOriginalCompatibleSplitHasItsActualFirstLineProjection.{u} := by
  unfold ExpectedOriginalCompatibleSplitHasItsActualFirstLineProjection
  intro K disk ν omega S L e G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := L.line.normedFiber
  let _ := L.line.realNormedFiber
  let _ := L.line.fiberBundle
  let _ := L.line.complexVectorBundle
  let _ := L.line.realVectorBundle
  let _ := L.line.splitFiberBundle
  let _ := L.splitRegularity.realBundle
  let _ := L.splitRegularity.smoothBundle
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ := FiberBundle.chartedSpace (B := Completion.Ambient disk) (HB := Model 4)
    (F := SplitModel) (E := L.line.SplitFiber)
  let _ := FiberBundle.chartedSpace (B := Completion.Ambient disk) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  classical
  intro hNormal
  let proj (q : ASDGeometry.Complement G) :
      L.line.SplitFiber q.val →L[ℂ] L.line.SplitFiber q.val :=
    (ContinuousLinearMap.inl ℂ (L.line.Fiber q.val) (L.line.DualFiber q.val)).comp
      (ContinuousLinearMap.fst ℂ (L.line.Fiber q.val) (L.line.DualFiber q.val))
  let P (q : ASDGeometry.Complement G) : E.Fiber q →L[ℂ] E.Fiber q :=
    ((e.val q.val).toContinuousLinearMap.comp (proj q)).comp (e.val q.val).symm.toContinuousLinearMap
  have hP (q : ASDGeometry.Complement G) (w : E.Fiber q) :
      P q w = e.val q.val (((e.val q.val).symm w).1, 0) := rfl
  refine ⟨P, hP, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    constructor
    · symm
      apply (ContinuousLinearMap.eq_adjoint_iff (P q) (P q)).2
      intro u v
      let a := (e.val q.val).symm u
      let b := (e.val q.val).symm v
      have hu : e.val q.val a = u := (e.val q.val).apply_symm_apply u
      have hv : e.val q.val b = v := (e.val q.val).apply_symm_apply v
      calc
        inner ℂ (P q u) v = L.line.splitHermitian q.val (a.1, 0) b := by
          rw [hP, ← hv]
          exact e.property.2.2.1 q.val (a.1, 0) b
        _ = L.line.splitHermitian q.val a (b.1, 0) := by
          simp only [NativeHermitianLine.splitHermitian, NativeHermitianLine.dualHermitian,
            map_zero, inner_zero_left, inner_zero_right, add_zero]
        _ = inner ℂ u (P q v) := by
          rw [hP, ← hu]
          exact (e.property.2.2.1 q.val a (b.1, 0)).symm
    · apply ContinuousLinearMap.ext
      intro w
      change P q (P q w) = P q w
      rw [hP q (P q w), hP q w, ContinuousLinearEquiv.symm_apply_apply]
  · intro q
    let gl := (trivializationAt ℂ L.line.Fiber q.val).continuousLinearEquivAt ℂ q.val
      (mem_baseSet_trivializationAt ℂ L.line.Fiber q.val)
    let _ : FiniteDimensional ℂ (L.line.Fiber q.val) := gl.symm.finiteDimensional
    let dEq : Module.Dual ℂ (L.line.Fiber q.val) ≃ₗ[ℂ] L.line.DualFiber q.val :=
      LinearMap.toContinuousLinearMap
    let _ : FiniteDimensional ℂ (L.line.DualFiber q.val) := dEq.finiteDimensional
    have hl : Module.finrank ℂ (L.line.Fiber q.val) = 1 :=
      gl.finrank_eq.trans (Module.finrank_self ℂ)
    have hd : Module.finrank ℂ (L.line.DualFiber q.val) = 1 := by
      rw [← dEq.finrank_eq, Subspace.dual_finrank_eq, hl]
    constructor
    · calc
        Module.finrank ℂ (E.Fiber q) = Module.finrank ℂ (L.line.SplitFiber q.val) :=
          (e.val q.val).finrank_eq.symm
        _ = 2 := by
          change Module.finrank ℂ (L.line.Fiber q.val × L.line.DualFiber q.val) = 2
          rw [Module.finrank_prod, hl, hd]
    · let block : L.line.SplitFiber q.val →ₗ[ℂ] L.line.SplitFiber q.val :=
        LinearMap.prodMap LinearMap.id 0
      have hConj : (P q).toLinearMap = (e.val q.val).toLinearEquiv.conj block := rfl
      calc
        LinearMap.trace ℂ (E.Fiber q) (P q).toLinearMap =
            LinearMap.trace ℂ (E.Fiber q) ((e.val q.val).toLinearEquiv.conj block) :=
          congrArg (LinearMap.trace ℂ (E.Fiber q)) hConj
        _ = LinearMap.trace ℂ (L.line.SplitFiber q.val) block :=
          LinearMap.trace_conj' block (e.val q.val).toLinearEquiv
        _ = LinearMap.trace ℂ (L.line.Fiber q.val) LinearMap.id +
            LinearMap.trace ℂ (L.line.DualFiber q.val) 0 :=
          LinearMap.trace_prodMap' LinearMap.id 0
        _ = 1 := by
          simp only [LinearMap.trace_id, map_zero, add_zero, hl, Nat.cast_one]
  · intro s hs q
    let ambient (a : ASDAdjoint.OriginalSection E) (x : ASDGeometry.Complement G) :
        TotalSpace SU2Model E.AmbientFiber := ⟨x.val, a x⟩
    have hBase : ContMDiffAt (𝓡 4) (𝓡 4) ∞
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) q :=
      (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)).contMDiffAt
    have hLift (a : ASDAdjoint.OriginalSection E) :
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun x => (⟨x, a x⟩ : TotalSpace SU2Model E.Fiber)) q ↔
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞ (ambient a) q := by
      rw [Bundle.contMDiffAt_section, Bundle.contMDiffAt_totalSpace]
      exact ⟨fun h => ⟨hBase, h⟩, fun h => h.2⟩
    let v (x : ASDGeometry.Complement G) : L.line.SplitFiber x.val :=
      (e.val x.val).symm (s x)
    have hv : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SplitModel)) ∞
        (fun x => (⟨x.val, v x⟩ : TotalSpace SplitModel L.line.SplitFiber)) q :=
      e.property.2.1.contMDiffAt.comp q ((hLift s).mp (hs q))
    have hPr : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SplitModel)) ∞
        (fun x => (⟨x.val, ((v x).1, 0)⟩ : TotalSpace SplitModel L.line.SplitFiber)) q := by
      apply Bundle.contMDiffAt_totalSpace.mpr
      refine ⟨hBase, ?_⟩
      have hc := (Bundle.contMDiffAt_totalSpace.mp hv).2
      let J : SplitModel →L[ℝ] SplitModel :=
        (ContinuousLinearMap.inl ℝ ℂ DualModel).comp (ContinuousLinearMap.fst ℝ ℂ DualModel)
      apply (J.contDiff.contMDiff.contMDiffAt.comp q hc).congr_of_eventuallyEq
      let a := trivializationAt ℂ L.line.Fiber q.val
      let b := trivializationAt DualModel L.line.DualFiber q.val
      have hqB : q.val ∈ b.baseSet := mem_baseSet_trivializationAt _ _ _
      filter_upwards [hBase.continuousAt.preimage_mem_nhds (b.open_baseSet.mem_nhds hqB)] with x hx
      change ((a ⟨x.val, (v x).1⟩).2, (b ⟨x.val, (0 : L.line.DualFiber x.val)⟩).2) =
        ((a ⟨x.val, (v x).1⟩).2, (0 : DualModel))
      rw [← b.continuousLinearMapAt_apply_of_mem ℂ hx, map_zero]
    apply (hLift (fun x => P x (s x))).mpr
    exact e.property.1.contMDiffAt.comp q hPr
  · intro q hq w
    exact hNormal ⟨q.val, hq⟩ w
  · intro side p hp q w
    let t : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
    let A := if side then L.outer else L.inner
    let F := if side then E.outer else E.inner
    let _ : A.IsLinear ℂ := by
      dsimp only [A]
      split <;> infer_instance
    let _ : F.IsLinear ℂ := by
      dsimp only [F]
      split <;> infer_instance
    have hb : q.val ∈ F.baseSet := by
      cases side
      · exact E.inner_end ⟨t, rfl⟩
      · exact E.outer_end ⟨t, rfl⟩
    have hEnd (c : SU2Model) :
        e.val q.val (A.symmL ℂ q.val (c 0), c 1 • A.continuousLinearMapAt ℂ q.val) =
          F.symmL ℂ q.val c := by
      cases side
      · exact e.property.2.2.2.2.2 t c
      · exact e.property.2.2.2.2.1 t c
    have hRead (z : E.Fiber q) :
        ASDReference.endCoefficient E side q z = F.continuousLinearMapAt ℂ q.val z := by
      rw [F.continuousLinearMapAt_apply_of_mem ℂ hb]
      cases side <;> rfl
    let c := ASDReference.endCoefficient E side q w
    let c' := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then c 0 else 0)
    have hw : (e.val q.val).symm w =
        (A.symmL ℂ q.val (c 0), c 1 • A.continuousLinearMapAt ℂ q.val) := by
      apply (e.val q.val).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hEnd]
      exact (F.symmL_continuousLinearMapAt hb w).symm.trans
        (congrArg (F.symmL ℂ q.val) (hRead w).symm)
    have hc' : e.val q.val (A.symmL ℂ q.val (c 0), 0) = F.symmL ℂ q.val c' := by
      have h0 : c' 0 = c 0 := rfl
      have h1 : c' 1 = 0 := rfl
      simpa only [h0, h1, zero_smul] using hEnd c'
    change ASDReference.endCoefficient E side q (P q w) = c'
    rw [hP, hw, hRead, hc']
    exact F.continuousLinearMapAt_symmL hb c'


end KnotHolonomy.ProofExecution20261113.OriginalCompatibleSplitHasItsActualFirstLineProjection
