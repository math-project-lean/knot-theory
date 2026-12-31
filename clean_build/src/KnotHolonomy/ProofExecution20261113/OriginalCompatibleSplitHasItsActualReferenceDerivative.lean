import KnotHolonomy.ProofExecution20261113.OriginalCompatibleSplitHasItsActualFirstLineProjection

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
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCompatibleSplitHasItsActualReferenceDerivative
universe u

def ExpectedOriginalCompatibleSplitHasItsActualReferenceDerivative : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (L : FramedLine.{u} disk S.completion)
    (e : SplitBundleIso S.completion L S.bundle),
    let G := S.completion
    let E := S.bundle
    let adj := S.adjoint
    let Aref := S.reference.val.val
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (E.Fiber q) := fun q => E.normedFiber q
    letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
    letI : ∀ q : ASDGeometry.Complement G, NormedSpace ℝ (E.Fiber q) := fun q => E.realNormedFiber q
    letI := E.fiberBundle
    letI := E.realVectorBundle
    letI := adj.fiberBundle
    letI := adj.vectorBundle
    letI := adj.smoothBundle
    (∀ (q : S.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
      e.val q.val (((e.val q.val).symm w).1, 0) = S.normalReduction.projection q w) →
    ∃ (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
      (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] (E.Fiber q →L[ℂ] E.Fiber q)),
      (∀ (q : ASDGeometry.Complement G) (w : E.Fiber q),
        P q w = e.val q.val (((e.val q.val).symm w).1, 0)) ∧
      (∀ q, (P q).adjoint = P q ∧ (P q).comp (P q) = P q) ∧
      (∀ q, Module.finrank ℂ (E.Fiber q) = 2 ∧ LinearMap.trace ℂ (E.Fiber q) (P q).toLinearMap = 1) ∧
      (∀ q v, (X q v).adjoint = X q v ∧ (X q v).comp (P q) + (P q).comp (X q v) = X q v) ∧
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, Aref.toFun (fun p => P p (s p)) q v - P q (Aref.toFun s q v) = X q v (s q)) ∧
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
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000

open private originalFiberSmooth smoothOriginalSection_surjective_at
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction

/-- Differentiate the same compatible first-line projection using the original reference connection. -/
theorem the_same_original_compatible_split_has_its_actual_reference_derivative :
    ExpectedOriginalCompatibleSplitHasItsActualReferenceDerivative.{u} := by
  unfold ExpectedOriginalCompatibleSplitHasItsActualReferenceDerivative
  intro K disk ν omega S L e G E adj Aref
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
  let _ : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (E.Fiber q) := fun q => E.normedFiber q
  let _ : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) := fun q => E.hermitianFiber q
  let _ : ∀ q : ASDGeometry.Complement G, NormedSpace ℝ (E.Fiber q) := fun q => E.realNormedFiber q
  let _ := E.fiberBundle
  let _ := E.realVectorBundle
  let _ := E.complexVectorBundle
  let _ := originalFiberSmooth E
  let _ := FiberBundle.chartedSpace (B := Completion.Ambient disk) (HB := Model 4)
    (F := SplitModel) (E := L.line.SplitFiber)
  let _ := FiberBundle.chartedSpace (B := Completion.Ambient disk) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  let _ : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => VectorBundle.finiteDimensional ℂ SU2Model E.Fiber q
  classical
  intro hNormal
  obtain ⟨P, hP, hProj, hRank, hSmooth, hNormalRead, hEndRead⟩ :=
    OriginalCompatibleSplitHasItsActualFirstLineProjection.the_same_original_compatible_split_has_its_actual_first_line_projection
      S L e hNormal
  let ps (s : ASDAdjoint.OriginalSection E) : ASDAdjoint.OriginalSection E :=
    fun q => P q (s q)
  have hPDiff (q : ASDGeometry.Complement G) (s : ASDAdjoint.OriginalSection E)
      (hs : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, s x⟩ : TotalSpace SU2Model E.Fiber)) q) :
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, ps s x⟩ : TotalSpace SU2Model E.Fiber)) q := by
    let ambient (a : ASDAdjoint.OriginalSection E) (x : ASDGeometry.Complement G) :
        TotalSpace SU2Model E.AmbientFiber := ⟨x.val, a x⟩
    have hBase := (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞) :
      ContMDiff (𝓡 4) (𝓡 4) ∞ (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk))
    have hBaseAt := (hBase q).mdifferentiableAt (by simp)
    have hLift (a : ASDAdjoint.OriginalSection E) :
        MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
          (fun x => (⟨x, a x⟩ : TotalSpace SU2Model E.Fiber)) q ↔
        MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) (ambient a) q := by
      rw [mdifferentiableAt_section, mdifferentiableAt_totalSpace]
      exact ⟨fun h => ⟨hBaseAt, h⟩, fun h => h.2⟩
    let v (x : ASDGeometry.Complement G) : L.line.SplitFiber x.val :=
      (e.val x.val).symm (s x)
    have hv : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SplitModel))
        (fun x => (⟨x.val, v x⟩ : TotalSpace SplitModel L.line.SplitFiber)) q :=
      (e.property.2.1.contMDiffAt.mdifferentiableAt (by simp)).comp q ((hLift s).mp hs)
    have hPr : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SplitModel))
        (fun x => (⟨x.val, ((v x).1, 0)⟩ : TotalSpace SplitModel L.line.SplitFiber)) q := by
      apply (mdifferentiableAt_totalSpace (𝓡 4) _).mpr
      refine ⟨hBaseAt, ?_⟩
      have hc := ((mdifferentiableAt_totalSpace (𝓡 4) _).mp hv).2
      let J : SplitModel →L[ℝ] SplitModel :=
        (ContinuousLinearMap.inl ℝ ℂ DualModel).comp (ContinuousLinearMap.fst ℝ ℂ DualModel)
      apply (J.differentiableAt.mdifferentiableAt.comp q hc).congr_of_eventuallyEq
      let a := trivializationAt ℂ L.line.Fiber q.val
      let b := trivializationAt DualModel L.line.DualFiber q.val
      have hqB : q.val ∈ b.baseSet := mem_baseSet_trivializationAt _ _ _
      filter_upwards [(hBase q).continuousAt.preimage_mem_nhds (b.open_baseSet.mem_nhds hqB)] with x hx
      change ((a ⟨x.val, (v x).1⟩).2, (b ⟨x.val, (0 : L.line.DualFiber x.val)⟩).2) =
        ((a ⟨x.val, (v x).1⟩).2, (0 : DualModel))
      rw [← b.continuousLinearMapAt_apply_of_mem ℂ hx, map_zero]
    have hProjected (x : ASDGeometry.Complement G) : ps s x = e.val x.val ((v x).1, 0) := hP x (s x)
    apply (hLift (ps s)).mpr
    apply ((e.property.1.contMDiffAt.mdifferentiableAt (by simp)).comp q hPr).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun x => congrArg (fun z => (⟨x.val, z⟩ : TotalSpace SU2Model E.AmbientFiber))
      (hProjected x)
  let Pr (q : ASDGeometry.Complement G) : E.Fiber q →L[ℝ] E.Fiber q :=
    (P q).restrictScalars ℝ
  let D (q : ASDGeometry.Complement G) (s : ASDAdjoint.OriginalSection E) :
      TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q :=
    Aref.toFun (ps s) q - (Pr q).comp (Aref.toFun s q)
  have hTensor (q : ASDGeometry.Complement G) : TensorialAt (𝓡 4) SU2Model (D q) q := by
    constructor
    · intro f s hf hs
      have hPsmul : ps (f • s) = f • ps s := by
        funext p
        exact (Pr p).map_smul (f p) (s p)
      have h₁ := Aref.isCovariantDerivativeOnUniv.leibniz (hPDiff q s hs) hf
      have h₂ := Aref.isCovariantDerivativeOnUniv.leibniz hs hf
      apply ContinuousLinearMap.ext
      intro v
      have hv₁ := DFunLike.congr_fun h₁ v
      have hv₂ := DFunLike.congr_fun h₂ v
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply] at hv₁ hv₂
      change Aref.toFun (ps (f • s)) q v - Pr q (Aref.toFun (f • s) q v) =
        f q • (Aref.toFun (ps s) q v - Pr q (Aref.toFun s q v))
      rw [hPsmul, hv₁, hv₂]
      have hp : ps s q = Pr q (s q) := rfl
      simp only [map_add, map_smul, smul_sub, hp]
      abel
    · intro s t hs ht
      have hPadd : ps (s + t) = ps s + ps t := by
        funext p
        exact (P p).map_add (s p) (t p)
      have h₁ := Aref.isCovariantDerivativeOnUniv.add (hPDiff q s hs) (hPDiff q t ht)
      have h₂ := Aref.isCovariantDerivativeOnUniv.add hs ht
      change Aref.toFun (ps (s + t)) q - (Pr q).comp (Aref.toFun (s + t) q) = D q s + D q t
      rw [hPadd, h₁, h₂]
      apply ContinuousLinearMap.ext
      intro v
      change Aref.toFun (ps s) q v + Aref.toFun (ps t) q v -
        Pr q (Aref.toFun s q v + Aref.toFun t q v) =
        Aref.toFun (ps s) q v - Pr q (Aref.toFun s q v) +
          (Aref.toFun (ps t) q v - Pr q (Aref.toFun t q v))
      rw [map_add]
      abel
  let T (q : ASDGeometry.Complement G) : E.Fiber q →L[ℝ] (TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q) :=
    TensorialAt.mkHom (D q) q (hTensor q)
  have hReadT (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
      (q : ASDGeometry.Complement G) : T q (s q) = D q s :=
    TensorialAt.mkHom_apply (hTensor q) ((hs q).mdifferentiableAt (by simp))
  have hScaled (c : ℂ) (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s) :
      ASDAdjoint.SmoothOriginalSection E (fun x => c • s x) := by
    intro q
    let f := trivializationAt SU2Model E.Fiber q
    have h := (Bundle.contMDiffAt_section q).mp (hs q)
    let k : SU2Model →L[ℝ] SU2Model := (c • ContinuousLinearMap.id ℂ SU2Model).restrictScalars ℝ
    apply (Bundle.contMDiffAt_section q).mpr
    apply (k.contDiff.contMDiff.contMDiffAt.comp q h).congr_of_eventuallyEq
    filter_upwards [f.open_baseSet.mem_nhds (mem_baseSet_trivializationAt SU2Model E.Fiber q)] with x hx
    change (f ⟨x, c • s x⟩).2 = c • (f ⟨x, s x⟩).2
    rw [← f.continuousLinearMapAt_apply_of_mem ℂ hx, ← f.continuousLinearMapAt_apply_of_mem ℂ hx, map_smul]
  have hConst (c : ℂ) (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
      (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
      Aref.toFun (fun p => c • s p) q v = c • Aref.toFun s q v := by
    have hLeibniz := S.reference.property.1
    unfold ASDConfiguration.ComplexLeibniz at hLeibniz
    have h := hLeibniz (fun _ => c) s contMDiff_const hs q v
    rw [mvfderiv_const] at h
    simpa only [zero_apply, zero_smul, add_zero] using h
  have hComplex (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) (c : ℂ) (w : E.Fiber q) :
      T q (c • w) v = c • T q w v := by
    obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q w
    have hPsmul : ps (fun x => c • s x) = fun x => c • ps s x := by
      funext p
      exact (P p).map_smul c (s p)
    calc
      T q (c • w) v = D q (fun x => c • s x) v := by
        rw [← hsq]
        exact DFunLike.congr_fun (hReadT _ (hScaled c s hs) q) v
      _ = c • D q s v := by
        change Aref.toFun (ps (fun x => c • s x)) q v - P q (Aref.toFun (fun x => c • s x) q v) =
          c • (Aref.toFun (ps s) q v - P q (Aref.toFun s q v))
        rw [hPsmul, hConst c (ps s) (hSmooth s hs) q v, hConst c s hs q v, map_smul, smul_sub]
      _ = c • T q w v := by rw [← hsq, hReadT s hs q]
  let Y (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) : E.Fiber q →ₗ[ℂ] E.Fiber q :=
    { toFun := fun w => T q w v
      map_add' := fun a b => by simp only [map_add, add_apply]
      map_smul' := fun c w => hComplex q v c w }
  let _ : ∀ q : ASDGeometry.Complement G, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => E.scalarTower q
  let _ : ∀ q : ASDGeometry.Complement G, SMulCommClass ℂ ℝ (E.Fiber q) :=
    fun _ => IsScalarTower.to_smulCommClass'
  let X (q : ASDGeometry.Complement G) : TangentSpace (𝓡 4) q →L[ℝ] (E.Fiber q →L[ℂ] E.Fiber q) := by
    let A := E.Fiber q
    let lin : TangentSpace (𝓡 4) q →ₗ[ℝ] (A →L[ℂ] A) :=
      { toFun := fun v => LinearMap.toContinuousLinearMap (Y q v)
        map_add' := fun v v' => by
          apply ContinuousLinearMap.ext
          intro w
          exact (T q w).map_add v v'
        map_smul' := fun r v => by
          apply ContinuousLinearMap.ext
          intro w
          exact (T q w).map_smul r v }
    refine ⟨lin, ?_⟩
    have hEmbedding := ContinuousLinearMap.isEmbedding_restrictScalars (𝕜 := ℂ) (E := A) (F := A) ℝ
    apply hEmbedding.continuous_iff.mpr
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) :=
      (tangentSpaceCastModel (𝓡 4) q).symm.toLinearEquiv.finiteDimensional
    let restriction := ContinuousLinearMap.restrictScalarsₗ
      (A := ℂ) (R := ℝ) (S := ℝ) (M₁ := A) (M₂ := A)
    let linR := restriction.comp lin
    exact linR.continuous_of_finiteDimensional
  have hRead (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
      (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
      Aref.toFun (ps s) q v - P q (Aref.toFun s q v) = X q v (s q) := by
    change D q s v = T q (s q) v
    exact DFunLike.congr_fun (hReadT s hs q).symm v
  have hPair (q : ASDGeometry.Complement G) (a b : E.Fiber q) :
      inner ℂ (P q a) b = inner ℂ a (P q b) :=
    (ContinuousLinearMap.eq_adjoint_iff (P q) (P q)).1 (hProj q).1.symm a b
  have hIdem (q : ASDGeometry.Complement G) (w : E.Fiber q) :
      P q (P q w) = P q w := DFunLike.congr_fun (hProj q).2 w
  refine ⟨P, X, hP, hProj, hRank, ?_, hRead, hSmooth, hNormalRead, hEndRead⟩
  intro q v
  constructor
  · symm
    apply (ContinuousLinearMap.eq_adjoint_iff (X q v) (X q v)).2
    intro a b
    obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q a
    obtain ⟨t, ht, htq⟩ := smoothOriginalSection_surjective_at E q b
    have hHerm := S.reference.property.2.1
    unfold ASDConfiguration.HermitianCompatible at hHerm
    have hLeft := hHerm (ps s) t (hSmooth s hs) ht q v
    have hRight := hHerm s (ps t) hs (hSmooth t ht) q v
    have hFns : (fun p => E.Hermitian p (ps s p) (t p)) =
        (fun p => E.Hermitian p (s p) (ps t p)) := funext fun p => hPair p (s p) (t p)
    rw [hFns, hRight] at hLeft
    change inner ℂ (Aref.toFun s q v) (P q (t q)) + inner ℂ (s q) (Aref.toFun (ps t) q v) =
      inner ℂ (Aref.toFun (ps s) q v) (t q) + inner ℂ (P q (s q)) (Aref.toFun t q v) at hLeft
    rw [← hsq, ← htq, ← hRead s hs q v, ← hRead t ht q v]
    simp only [inner_sub_left, inner_sub_right]
    rw [hPair q (Aref.toFun s q v) (t q), ← hPair q (s q) (Aref.toFun t q v)]
    linear_combination -hLeft
  · apply ContinuousLinearMap.ext
    intro w
    obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q w
    have hPps : ps (ps s) = ps s := funext fun p => hIdem p (s p)
    change X q v (P q w) + P q (X q v w) = X q v w
    rw [← hsq, ← hRead s hs q v, ← hRead (ps s) (hSmooth s hs) q v, hPps, map_sub, hIdem]
    abel


end KnotHolonomy.ProofExecution20261113.OriginalCompatibleSplitHasItsActualReferenceDerivative
