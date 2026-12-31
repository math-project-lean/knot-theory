import KnotHolonomy.ProofExecution20261113.OriginalTwoOuterColumnsShareTheActualDeterminantFrame
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 64000
set_option synthInstance.maxHeartbeats 3000000
set_option maxHeartbeats 230000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Bundle Matrix InnerProductSpace BigOperators
open KnotHolonomy.ProofExecution20261113.OriginalTwoOuterColumnsShareTheActualDeterminantFrame
open private ColumnFrame.smoothScale ColumnFrame.smooth_iff ColumnFrame.basisCoord ColumnFrame.smoothBasis from
  KnotHolonomy.ProofExecution20261113.OriginalTwoOuterColumnsShareTheActualDeterminantFrame
open private originalFiberSmooth from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private derivative_in_line curvature_read from
  KnotHolonomy.ProofExecution20261113.OriginalOneGlobalEigenvectorReadsTheActualScalarPrimitive

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSignedAxesSupplyTheSameColumnCurvature

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

abbrev Direction (G : Completion.Geometry d) := by
  letI := G.ambientCharts
  exact TangentSpace (𝓡 4) (M := ASDGeometry.Complement G)
abbrev Coefficient (G : Completion.Geometry d) :=
  ∀ q : ASDGeometry.Complement G, Direction G q →L[ℝ] ℂ
abbrev Eval (E : FramedSU2Bundle.{u} d G) :=
  ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] ℂ
abbrev Axis (E : FramedSU2Bundle.{u} d G) := ASDAdjoint.CovariantTensor E 0
abbrev SectionOf (E : FramedSU2Bundle.{u} d G) := ASDAdjoint.OriginalSection E
abbrev Smooth {E : FramedSU2Bundle.{u} d G} (s : SectionOf E) := ASDAdjoint.SmoothOriginalSection E s
abbrev Connection (E : FramedSU2Bundle.{u} d G) := ASDConfiguration.SmoothSU2Connection E

variable {E : FramedSU2Bundle.{u} d G}

def axisMap (N : Axis E) (q : ASDGeometry.Complement G) :=
  ASDAdjoint.AdjointFiber.toEnd _ (N q 0)
abbrev axisParallel (N : Axis E) (A : Connection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∀ s : SectionOf E, Smooth s →
    Smooth (E := E) (fun p => axisMap N p (s p)) ∧
    ∀ (q : ASDGeometry.Complement G) (v : Direction G q),
      A.val.val (fun p => axisMap N p (s p)) q v = axisMap N q (A.val.val s q v)
abbrev NoncentralAxis (N : Axis E) : Prop :=
  ∀ q : ASDGeometry.Complement G, Module.finrank ℂ (E.Fiber q) = 2 ∧
    ¬ ∃ z : ℂ, ∀ w : E.Fiber q, axisMap N q w = z • w

def readD (A : Connection E) (s : SectionOf E) (L : Eval E) : Coefficient G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun q => ((L q).restrictScalars ℝ).comp (A.val.val s q)

abbrev parallelWith (A : Connection E) (r : Coefficient G) (s : SectionOf E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∀ (q : ASDGeometry.Complement G) (v : Direction G q), A.val.val s q v = r q v • s q

def projected (N : Axis E) (s : SectionOf E) : SectionOf E :=
  fun p => twiceProjection (axisMap N p) (s p)

private theorem connection_add (A : Connection E) (s t : SectionOf E)
    (hs : Smooth s) (ht : Smooth t) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G) (v : Direction G q),
      A.val.val (s+t) q v = A.val.val s q v + A.val.val t q v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q v
  exact DFunLike.congr_fun (A.val.val.isCovariantDerivativeOnUniv.add
    ((hs q).mdifferentiableAt (by simp)) ((ht q).mdifferentiableAt (by simp)) (mem_univ q)) v

private theorem connection_const (A : Connection E) (a : ℂ) (s : SectionOf E)
    (hs : Smooth s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G) (v : Direction G q),
      A.val.val (fun p => a • s p) q v = a • A.val.val s q v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q v
  have h := A.property.1 (fun _ => a) s contMDiff_const hs q v
  rw [mvfderiv_const,zero_apply,zero_smul,add_zero] at h
  exact h

private theorem signed_axis (C : ColumnFrame E) (A : Connection E) (N : Axis E)
    (h : axisParallel N A) (hu : ∀ q, ‖N q 0‖ = 1)
    (hsq : ∀ (q : ASDGeometry.Complement G) (w : E.Fiber q),
      axisMap N q (axisMap N q w) = -w)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let n : Axis E := fun q => ε • N q
    axisParallel n A ∧ (∀ q, ‖n q 0‖ = 1) ∧
      ∀ (q : ASDGeometry.Complement G) (w : E.Fiber q),
        axisMap n q (axisMap n q w) = -w := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro n
  rcases hε with hε | hε
  · have he : n = N := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      change ε • (N q v) = N q v
      rw [hε, one_smul]
    rw [he]
    exact ⟨h,hu,hsq⟩
  · have he (q : ASDGeometry.Complement G) : n q 0 = -(N q 0) := by simp [n,hε]
    have ha (q : ASDGeometry.Complement G) (w : E.Fiber q) :
        axisMap n q w = -axisMap N q w := by
      unfold axisMap
      rw [he]
      rfl
    refine ⟨?_,fun q => by rw [he,norm_neg,hu],?_⟩
    · intro s hs
      let Y : SectionOf E := fun p => axisMap N p (s p)
      have hY : Smooth Y := (h s hs).1
      have hEq : (fun p => axisMap n p (s p)) = (fun p => (-1 : ℂ) • Y p) := by
        funext p
        rw [ha,neg_one_smul]
      change Smooth (E := E) (fun p => axisMap n p (s p)) ∧ _
      rw [hEq]
      refine ⟨ColumnFrame.smoothScale C _ Y contMDiff_const hY,?_⟩
      intro q v
      rw [connection_const A _ Y hY,neg_one_smul,ha]
      exact congrArg Neg.neg ((h s hs).2 q v)
    · intro q w
      rw [ha,ha,map_neg,neg_neg,hsq]

private theorem project_parallel (C : ColumnFrame E) (A : Connection E) (N : Axis E)
    (h : axisParallel N A) (s : SectionOf E) (hs : Smooth s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Smooth (projected N s) ∧
    ∀ (q : ASDGeometry.Complement G) (v : Direction G q),
      A.val.val (projected N s) q v = twiceProjection (axisMap N q) (A.val.val s q v) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let Y : SectionOf E := fun p => axisMap N p (s p)
  have hY : Smooth Y := (h s hs).1
  let t : SectionOf E := fun p => (-Complex.I) • Y p
  have ht : Smooth t := ColumnFrame.smoothScale C _ Y contMDiff_const hY
  have he : projected N s = s + t := by
    funext p
    change s p - Complex.I • Y p = s p + (-Complex.I) • Y p
    rw [neg_smul,sub_eq_add_neg]
  rw [he]
  constructor
  · apply (ColumnFrame.smooth_iff C _).mpr
    simp only [Pi.add_apply,map_add]
    exact ((ColumnFrame.smooth_iff C _).mp hs).add ((ColumnFrame.smooth_iff C _).mp ht)
  · intro q v
    rw [connection_add A s t hs ht]
    change A.val.val s q v + A.val.val (fun p => (-Complex.I) • Y p) q v =
      A.val.val s q v - Complex.I • axisMap N q (A.val.val s q v)
    rw [connection_const A _ Y hY,neg_smul,← (h s hs).2,sub_eq_add_neg]

private theorem first_column_solution (C : ColumnFrame E) (B : Connection E) (J : Axis E)
    (h : axisParallel J B)
    (hj : ∀ (q : ASDGeometry.Complement G) (w : E.Fiber q),
      axisMap J q w = Complex.I • ((2 : ℂ) • (C.coord 0 q w • C.basisSection 0 q) - w)) :
    parallelWith B (readD B (C.basisSection 0) (C.coord 0)) (C.basisSection 0) ∧
    ∀ q, axisMap J q (C.basisSection 0 q) = Complex.I • C.basisSection 0 q := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let e := C.basisSection 0
  have he (q : ASDGeometry.Complement G) : axisMap J q (e q) = Complex.I • e q := by
    unfold e
    rw [hj,ColumnFrame.basisCoord C,one_smul,two_smul,add_sub_cancel_right]
  refine ⟨?_,he⟩
  intro q v
  let w := B.val.val e q v
  have hw : axisMap J q w = Complex.I • w :=
    derivative_in_line E B J e (ColumnFrame.smoothBasis C 0)
      (h e (ColumnFrame.smoothBasis C 0)).2 he q v
  rw [hj] at hw
  have h₂ := (smul_right_injective _ Complex.I_ne_zero) hw
  have h3 : (2 : ℂ) • (C.coord 0 q w • C.basisSection 0 q) = (2 : ℂ) • w := by
    exact (sub_eq_iff_eq_add.mp h₂).trans (two_smul ℂ w).symm
  exact ((smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)) h3).symm

abbrev SmoothEval (L : Eval E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∀ s : SectionOf E, Smooth s →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => L q (s q))

abbrev Field (G : Completion.Geometry d) := ASDConfiguration.VectorField (G := G)
abbrev Test {G : Completion.Geometry d} (X : Field G) := ASDConfiguration.SmoothVectorField X

abbrev SmoothForm (r : Coefficient G) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∀ X : Field G, Test X →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => r q (X q))

def curlRead (r : Coefficient G) (X Y : Field G) (q : ASDGeometry.Complement G) : ℂ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact mvfderiv (𝓡 4) (fun p => r p (Y p)) q (X q) -
    mvfderiv (𝓡 4) (fun p => r p (X p)) q (Y q) -
    r q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)

def columnCurvature (A : Connection E) (s : SectionOf E) (L : Eval E)
    (X Y : Field G) (q : ASDGeometry.Complement G) : ℂ :=
  L q (ASDClosedGraph.nativeCurvatureAction E A.val.val X Y s q)

private theorem smoothDirectionalSection (A : Connection E) (s : SectionOf E)
    (hs : Smooth s) (X : Field G) (hX : Test X) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    Smooth (E := E) (fun p => A.val.val s p (X p)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := originalFiberSmooth E
  have h := A.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
  intro p
  exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hX p)

private theorem smoothReadD (A : Connection E) (s : SectionOf E) (L : Eval E)
    (hs : Smooth s) (hL : SmoothEval L) : SmoothForm (readD A s L) :=
  fun X hX => hL _ (smoothDirectionalSection A s hs X hX)

private theorem continuousColumnCurvature (A : Connection E) (s : SectionOf E)
    (L : Eval E) (hs : Smooth s) (hL : SmoothEval L) (X Y : Field G)
    (hX : Test X) (hY : Test Y) :
    Continuous (columnCurvature A s L X Y) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let P := ASDGeometry.Complement G
  let _ : IsManifold (𝓡 4) (minSmoothness ℝ 2) P :=
    IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold (𝓡 4) (∞ + 1) P :=
    by simpa using (inferInstance : IsManifold (𝓡 4) ∞ P)
  have hb : Test (_root_.VectorField.mlieBracket (𝓡 4) X Y) :=
    fun q => (hX q).mlieBracket_vectorField (hY q) (by simp)
  have h₁ := smoothReadD A _ L (smoothDirectionalSection A s hs Y hY) hL X hX
  have h₂ := smoothReadD A _ L (smoothDirectionalSection A s hs X hX) hL Y hY
  have h₃ := smoothReadD A s L hs hL _ hb
  unfold columnCurvature ASDClosedGraph.nativeCurvatureAction
  simp only [map_sub]
  exact ((h₁.sub h₂).sub h₃).continuous

/-- Read the derivative before dividing. At zeros of L(s) no inverse is used. -/
private theorem numerator_identity (A : Connection E) (s : SectionOf E) (L : Eval E)
    (hs : Smooth s) (hL : SmoothEval L) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let h := fun q => L q (s q)
    let z := readD A s L
    (∀ (q : ASDGeometry.Complement G) (v : Direction G q),
      h q • A.val.val s q v = z q v • s q) →
    ∀ X Y : Field G, Test X → Test Y → ∀ q,
      h q * columnCurvature A s L X Y q =
        h q * curlRead z X Y q -
        mvfderiv (𝓡 4) h q (X q) * z q (Y q) +
        mvfderiv (𝓡 4) h q (Y q) * z q (X q) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro h z hline X Y hX hY q
  have hh : ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ h := hL s hs
  have hz : SmoothForm z := smoothReadD A s L hs hL
  have ordered (D : Field G) (hD : Test D) (v : Direction G q) :
      h q * L q (A.val.val (fun p => A.val.val s p (D p)) q v) =
        z q (D q) * z q v +
        mvfderiv (𝓡 4) (fun p => z p (D p)) q v * h q -
        mvfderiv (𝓡 4) h q v * z q (D q) := by
    let t : SectionOf E := fun p => A.val.val s p (D p)
    have ht : Smooth t := smoothDirectionalSection A s hs D hD
    have he : (fun p => h p • t p) = (fun p => z p (D p) • s p) :=
      funext fun p => hline p (D p)
    have h₁ := A.property.1 h t hh ht q v
    have h₂ := A.property.1 (fun p => z p (D p)) s (hz D hD) hs q v
    rw [he,h₂] at h₁
    have h₃ := congrArg (L q) h₁
    simp only [map_add,map_smul,smul_eq_mul] at h₃
    exact eq_sub_of_add_eq h₃.symm
  let Z := _root_.VectorField.mlieBracket (𝓡 4) X Y q
  have he : L q (A.val.val s q Z) = z q Z := rfl
  unfold columnCurvature ASDClosedGraph.nativeCurvatureAction curlRead
  rw [map_sub,map_sub,he,mul_sub,mul_sub,ordered Y hY,ordered X hX]
  ring

theorem same_curvature_on_the_column :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.GeometryConditions →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E) (n J : ASDAdjoint.CovariantTensor E 0)
      (F Z : ASDClosedGraph.TwoForm E)
      (s e : ASDAdjoint.OriginalSection E) (L M : ∀ q : P, E.Fiber q →L[ℂ] ℂ),
      ASDAdjoint.SmoothOriginalSection E s → ASDAdjoint.SmoothOriginalSection E e →
      (∀ a : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => L q (a q))) →
      (∀ a : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => M q (a q))) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
      (∀ (q : P) (v : Fin 2 → Tan q),
        F q v = ⟪n q 0,F q v⟫_ℝ • n q 0) →
      (∀ᵐ q ∂S.measure, ∀ v : Fin 2 → Tan q,
        Z q v = ⟪n q 0,F q v⟫_ℝ • J q 0) →
      (∀ q, ASDAdjoint.AdjointFiber.toEnd _ (n q 0) (s q) = Complex.I • s q) →
      (∀ q, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (e q) = Complex.I • e q) →
      (∀ q, M q (e q) = 1) →
      (∀ (q : P) (v : Tan q), B.val.val e q v = M q (B.val.val e q v) • e q) →
      ∀ X Y : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y → ∀ q : P,
        L q (ASDClosedGraph.nativeCurvatureAction E A.val.val X Y s q) =
          L q (s q) * (mvfderiv (𝓡 4) (fun p => M p (B.val.val e p (Y p))) q (X q) -
            mvfderiv (𝓡 4) (fun p => M p (B.val.val e p (X p))) q (Y q) -
            M q (B.val.val e q (_root_.VectorField.mlieBracket (𝓡 4) X Y q))) := by
  intro K disk ν omega S G P E Tan
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ : MeasurableSpace P := borel P
  intro hS A B n J F Z s e L M hs he hL hM hF hZ hfn hzj hsn hej hone hfirst X Y hX hY
  let _ : Measure.IsOpenPosMeasure S.measure :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G S.metricData.metric S.measure hS.volume
  have hae : columnCurvature A s L X Y =ᵐ[S.measure]
      (fun q => L q (s q) * columnCurvature B e M X Y q) := by
    filter_upwards [hzj] with q hq
    let v : Fin 2 → Direction G q := ![X q,Y q]
    let t : ℝ := ⟪n q 0,F q v⟫_ℝ
    unfold columnCurvature
    rw [hF X Y s hX hY hs q,hZ X Y e hX hY he q,hfn q v,hq v]
    change L q ((t : ℂ) • ASDAdjoint.AdjointFiber.toEnd _ (n q 0) (s q)) =
      L q (s q) * M q ((t : ℂ) • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (e q))
    rw [hsn,hej,map_smul,map_smul,map_smul,map_smul,hone]
    simp only [smul_eq_mul]
    ring
  have hpt := Measure.eq_of_ae_eq hae
    (continuousColumnCurvature A s L hs hL X Y hX hY)
    ((hL s hs).continuous.mul (continuousColumnCurvature B e M he hM X Y hX hY))
  intro q
  have hd : columnCurvature B e M X Y q = curlRead (readD B e M) X Y q :=
    curvature_read E B e M (readD B e M) he hone (fun _ _ => rfl)
      hfirst (smoothReadD B e M he hM) X Y hX hY q
  exact (congrFun hpt q).trans (congrArg (L q (s q) * ·) hd)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.GeometryConditions →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E) (n J : ASDAdjoint.CovariantTensor E 0)
      (F Z : ASDClosedGraph.TwoForm E)
      (s e : ASDAdjoint.OriginalSection E) (L M : ∀ q : P, E.Fiber q →L[ℂ] ℂ),
      ASDAdjoint.SmoothOriginalSection E s → ASDAdjoint.SmoothOriginalSection E e →
      (∀ a : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => L q (a q))) →
      (∀ a : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun q => M q (a q))) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
      (∀ (q : P) (v : Fin 2 → Tan q),
        F q v = ⟪n q 0,F q v⟫_ℝ • n q 0) →
      (∀ᵐ q ∂S.measure, ∀ v : Fin 2 → Tan q,
        Z q v = ⟪n q 0,F q v⟫_ℝ • J q 0) →
      (∀ q, ASDAdjoint.AdjointFiber.toEnd _ (n q 0) (s q) = Complex.I • s q) →
      (∀ q, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (e q) = Complex.I • e q) →
      (∀ q, M q (e q) = 1) →
      (∀ (q : P) (v : Tan q), B.val.val e q v = M q (B.val.val e q v) • e q) →
      ∀ X Y : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y → ∀ q : P,
        L q (ASDClosedGraph.nativeCurvatureAction E A.val.val X Y s q) =
          L q (s q) * (mvfderiv (𝓡 4) (fun p => M p (B.val.val e p (Y p))) q (X q) -
            mvfderiv (𝓡 4) (fun p => M p (B.val.val e p (X p))) q (Y q) -
            M q (B.val.val e q (_root_.VectorField.mlieBracket (𝓡 4) X Y q))) := same_curvature_on_the_column.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSignedAxesSupplyTheSameColumnCurvature
