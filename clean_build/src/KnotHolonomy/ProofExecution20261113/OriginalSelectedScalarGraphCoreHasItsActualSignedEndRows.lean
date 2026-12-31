import KnotHolonomy.ProofExecution20261113.OriginalPerturbationGradientsConvergeOnTheirActualTwoEnds
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductHasItsActualContinuousSignedTangentSections

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 18000000

open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPerturbationUncutGradientMeasure
open OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows

universe u

/-- Finite coefficient reconstruction uses only direct alternating/multilinear algebra.
These local helper proofs preserve the exact original mathematical rows, without
importing a historical module solely for its private algebraic utilities. -/
private abbrev Args (d : ℕ) := Fin d → ℝ

private abbrev Slots (d : ℕ) := Fin d → Fin d → Fin d → ℝ

private def tripleEval {d : ℕ} (B : Slots d) (u v w : Args d) : ℝ :=
  ∑ l : Fin d, ∑ r : Fin d, ∑ t : Fin d, u l * v r * w t * B l r t

private theorem ordered_pair_expands
    {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
    (β : V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 4 → V) (i j : Fin 4) :
    β ![e i,e j] = ∑ k : Fin 6,
      ((if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then (1 : ℝ) else 0) -
       (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then (1 : ℝ) else 0)) *
        β ![e (ASDGeometry.pairFirst k),e (ASDGeometry.pairSecond k)] := by
  have hDiag (v : V) : β ![v,v] = 0 :=
    β.map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) (by rfl) (by decide)
  have hSwap (v w : V) : β ![v,w] = -β ![w,v] := by
    have h : ![w,v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v,w] := by
      funext k
      fin_cases k <;> rfl
    have he := β.toAlternatingMap.map_swap ![w,v] (i := 0) (j := 1) (by decide)
    rw [h] at he
    exact he
  fin_cases i <;> fin_cases j <;>
    simp [ASDGeometry.pairFirst, ASDGeometry.pairSecond, Fin.sum_univ_succ, hDiag] <;>
    exact hSwap _ _

private theorem eval_pair_sum {d : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (B : MultilinearMap ℝ (fun _ : Fin 2 => V) ℝ)
    (s t : Args d) (v w : Fin d → V) :
    B ![∑ r : Fin d, s r • v r, ∑ r : Fin d, t r • w r] =
      ∑ r : Fin d, ∑ a : Fin d, s r * t a * B ![v r,w a] := by
  let W := ∑ a : Fin d, t a • w a
  let L := B.toLinearMap ![0, W] (0 : Fin 2)
  have hL (u : V) : L u = B ![u,W] := by
    change B (Function.update ![0,W] 0 u) = _
    apply congrArg B
    funext i
    fin_cases i <;> simp
  change B ![∑ r : Fin d, s r • v r,W] = _
  rw [← hL, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, hL]
  let R := B.toLinearMap ![v r,0] (1 : Fin 2)
  have hR (u : V) : R u = B ![v r,u] := by
    change B (Function.update ![v r,0] 1 u) = _
    apply congrArg B
    funext i
    fin_cases i <;> simp
  rw [← hR, show W = _ from rfl, map_sum]
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, hR]
  ring

private theorem eval_triple_sum {d : ℕ} {V : Type*} [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] (T : V [×3]→L[ℝ] ℝ)
    (s t u : Args d) (v w y : Fin d → V) :
    T ![∑ r : Fin d, s r • v r, ∑ r : Fin d, t r • w r, ∑ r : Fin d, u r • y r] =
      tripleEval (fun a b c => T ![v a,w b,y c]) s t u := by
  have hCons (a b c : V) : Fin.cons a ![b,c] = ![a,b,c] := by
    funext i
    fin_cases i <;> rfl
  let L : V →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin 2 => V) ℝ :=
    T.toMultilinearMap.curryLeft
  have hRead (a b c : V) : L a ![b,c] = T ![a,b,c] := by
    change T (Fin.cons a ![b,c]) = _
    rw [hCons]
  let W := ∑ r : Fin d, t r • w r
  let Y := ∑ r : Fin d, u r • y r
  change T ![∑ r : Fin d, s r • v r,W,Y] = _
  calc
    _ = L (∑ r : Fin d, s r • v r) ![W,Y] := (hRead _ _ _).symm
    _ = ∑ a : Fin d, s a * L (v a) ![W,Y] := by
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    _ = _ := by
      unfold tripleEval
      refine Finset.sum_congr rfl fun a _ => ?_
      change s a * (L (v a) ![∑ r : Fin d, t r • w r,∑ r : Fin d, u r • y r]) = _
      rw [eval_pair_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hRead]
      ring

private def skewSlot (i j : Fin 4) (k : Fin 6) : ℝ :=
  (if i = ASDGeometry.pairFirst k ∧ j = ASDGeometry.pairSecond k then 1 else 0) -
  (if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0)

private theorem abs_skewSlot (i j : Fin 4) (k : Fin 6) : |skewSlot i j k| ≤ 1 := by
  classical
  unfold skewSlot
  split <;> split <;> norm_num

private theorem end_l2_finite_row
    {P Q ι κ : Type*} [MeasurableSpace P] [MeasurableSpace Q] [Fintype ι]
    [Fintype κ] (μ : Measure P) (U : Set P) (η : Measure Q)
    (j : Q → P) (hj : MeasurePreserving j η (μ.restrict U))
    (w : P → ι → ℝ) (hW : ∀ i, Measurable (fun q => w q i))
    (hB : ∀ q i, |w q i| ≤ 1) (idx : ι → κ) :
    ∃ L : Lp (EuclideanSpace ℝ κ) 2 μ →L[ℝ] Lp ℝ 2 η,
      ∀ f, (fun x => L f x) =ᵐ[η] fun x => ∑ i, w (j x) i * f (j x) (idx i) := by
  classical
  let Z := EuclideanSpace ℝ κ
  let m := μ.restrict U
  let p (i : ι) : Z →L[ℝ] ℝ := PiLp.proj 2 (fun _ : κ => ℝ) (idx i)
  let field (q : P) : Z →L[ℝ] ℝ := ∑ i, w q i • p i
  have hFieldMeas : AEStronglyMeasurable field m := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact (hW i).aestronglyMeasurable.smul aestronglyMeasurable_const
  have hProj (i : ι) : ‖p i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖z (idx i)‖ ≤ 1 * ‖z‖
    rw [one_mul]
    exact PiLp.norm_apply_le z (idx i)
  have hFieldBound (q : P) : ‖field q‖ ≤ (Fintype.card ι : ℝ) := calc
    _ ≤ ∑ i : ι, ‖w q i • p i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      simpa only [one_mul] using mul_le_mul (hB q i) (hProj i) (norm_nonneg _) zero_le_one
    _ = _ := by simp
  have hFieldRead (q : P) (z : Z) : field q z = ∑ i, w q i * z (idx i) := by
    have hp (i : ι) : p i z = z (idx i) := rfl
    simp only [field, _root_.sum_apply, _root_.smul_apply,
      hp, smul_eq_mul]
  let hFieldLp : MemLp field ∞ m :=
    memLp_top_of_bound hFieldMeas (Fintype.card ι) (ae_of_all _ hFieldBound)
  let eval : (Z →L[ℝ] ℝ) →L[ℝ] Z →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (Z →L[ℝ] ℝ)
  let fieldLp : Lp Z 2 m →L[ℝ] Lp ℝ 2 m := (eval.holderL m ∞ 2 2) (hFieldLp.toLp field)
  have hLe : m ≤ (1 : ℝ≥0∞) • μ := by
    simpa only [one_smul] using (Measure.restrict_le_self : m ≤ μ)
  let restr : Lp Z 2 μ →L[ℝ] Lp Z 2 m := Lp.LpToLpOfMeasureLeSMul (p := 2) (by simp) hLe
  let pull : Lp ℝ 2 m →ₗᵢ[ℝ] Lp ℝ 2 η := Lp.compMeasurePreservingₗᵢ ℝ j hj
  refine ⟨pull.toContinuousLinearMap.comp (fieldLp.comp restr), ?_⟩
  intro f
  have hRead : (fun q => fieldLp (restr f) q) =ᵐ[m] fun q => ∑ i, w q i * f q (idx i) := by
    filter_upwards [eval.coeFn_holder (r := 2) (hFieldLp.toLp field) (restr f),
      hFieldLp.coeFn_toLp, Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (by simp) hLe f]
      with q h1 h2 h3
    calc
      _ = eval ((hFieldLp.toLp field) q) ((restr f) q) := h1
      _ = field q (f q) := by
        have hr : restr f q = f q := h3
        rw [h2,hr]
        rfl
      _ = _ := hFieldRead q (f q)
  exact (Lp.coeFn_compMeasurePreserving (fieldLp (restr f)) hj).trans
    (hj.quasiMeasurePreserving.ae_eq_comp hRead)

/-- Recode the actual two signed cylinders on the full coefficient spaces.
The raw covariant jet evaluation is asserted only for smooth tensors. -/
theorem the_same_selected_scalar_graph_core_has_its_actual_signed_end_rows :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    let g := S.metricData.metric;
    let μ := S.measure;
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
    let e := CovariantSobolev.metricFrame g;
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
    let read0 := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
    let read1 := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4));
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    S.GeometryConditions →
    ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
      (frame : ∀ (side : Bool) (q : nativeEndRegion G side),
        Fin 4 → TangentSpace (𝓡 4) q.val),
      let z := fun (side : Bool) (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x);
      let j := fun side x => (z side x).val;
      let N := uncutRealTimeProduct K ν;
      (∀ side, ActualUncutEndRead S side (c side)) ∧
      (∀ side, MeasurePreserving (j side) (N side) (μ.restrict (nativeEndRegion G side))) ∧
      (∀ side i, Continuous (fun q : nativeEndRegion G side =>
        (⟨q.val,frame side q i⟩ : TangentBundle (𝓡 4) P))) ∧
      (∀ (side : Bool) (q : nativeEndRegion G side) (i k : Fin 4),
        g.tensor q.val (frame side q i) (frame side q k) = if i = k then 1 else 0) ∧
      (∀ (side : Bool) (q : nativeEndRegion G side),
        0 < ASDGeometry.orientationForm G q.val (frame side q)) ∧
      (∀ (side : Bool) (w : NativeEndCylinder K side),
        let p : UnitS3 × Completion.PositiveTime :=
          (w.1.val,⟨w.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) w.2.property⟩);
        ∃ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
          ASDGeometry.endPoint G side p hp = (c side w).val ∧
          ∀ i : Fin 4,
            let Kb := ASDGeometry.endKnot (K := K) side;
            let b := ASDGeometry.endBoundaryPoint G side p hp;
            let spatial := fun l : Fin 3 =>
              mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b
                (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b l);
            let v : Fin 4 → TangentSpace Completion.ambientEndModel p :=
              Fin.cons (0, ASDGeometry.endTimeSign side) (fun l => (spatial l,0));
            HEq (frame side (c side w) i) (ASDGeometry.endVector G side p hp (v i))) ∧
      ∃ (coeff : Bool → P → Fin 4 → Fin 4 → ℝ)
        (B : ∀ side : Bool, Fin 4 → Fin 4 →
            Lp (EuclideanSpace ℝ (Fin 6)) 2 μ →L[ℝ] Lp ℝ 2 (N side))
        (J : ∀ side : Bool, Fin 4 → Fin 4 → Fin 4 →
            Lp (EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)) 2 μ →L[ℝ] Lp ℝ 2 (N side)),
        (∀ side i a, Measurable (fun q => coeff side q i a)) ∧
        (∀ side q i a, |coeff side q i a| ≤ 1) ∧
        (∀ side (q : P), q ∉ nativeEndRegion G side → ∀ i a, coeff side q i a = 0) ∧
        (∀ (side : Bool) (q : nativeEndRegion G side) (i a : Fin 4),
          coeff side q.val i a = g.tensor q.val (frame side q i) (e q.val a)) ∧
        (∀ (side : Bool) (q : nativeEndRegion G side) (i : Fin 4),
          frame side q i = ∑ a : Fin 4, coeff side q.val i a • e q.val a) ∧
        (∀ (v : Lp (EuclideanSpace ℝ (Fin 6)) 2 μ) (side : Bool) (i l : Fin 4),
          (fun x => B side i l v x) =ᵐ[N side] fun x =>
            ∑ a : Fin 4 × Fin 4 × Fin 6,
              (coeff side (j side x) i a.1 * coeff side (j side x) l a.2.1 *
                ((if a.1 = ASDGeometry.pairFirst a.2.2 ∧ a.2.1 = ASDGeometry.pairSecond a.2.2
                    then (1 : ℝ) else 0) -
                 (if a.2.1 = ASDGeometry.pairFirst a.2.2 ∧ a.1 = ASDGeometry.pairSecond a.2.2
                    then (1 : ℝ) else 0))) * v (j side x) a.2.2) ∧
        (∀ (v : Lp (EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4)) 2 μ)
          (side : Bool) (i l m : Fin 4),
          (fun x => J side i l m v x) =ᵐ[N side] fun x =>
            ∑ a : Fin 4 × Fin 4 × Fin 4,
              (coeff side (j side x) i a.1 * coeff side (j side x) l a.2.1 *
                coeff side (j side x) m a.2.2) * v (j side x) a) ∧
        (∀ (β : F) (hβ : MemLp (read0 β) 2 μ) (side : Bool) (i k : Fin 4),
          (fun x => B side i k (hβ.toLp (read0 β)) x) =ᵐ[N side] fun x =>
            β (j side x) ![frame side (z side x) i, frame side (z side x) k]) ∧
        (∀ (β : F)
          (_hSmooth : CovariantSobolev.SmoothTensor ℝ (fun q => (β q).toContinuousMultilinearMap))
          (hβ : MemLp (read1 β) 2 μ) (side : Bool) (i k l : Fin 4),
          (fun x => J side i k l (hβ.toLp (read1 β)) x) =ᵐ[N side] fun x =>
            CovariantSobolev.jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1 (j side x)
              ![frame side (z side x) i,frame side (z side x) k,frame side (z side x) l]) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ F e Dref read0 read1 hFrames hGeom
  obtain ⟨c,hOpen,hActual,hMP⟩ :=
    actual_uncut_gradient_coordinates_preserve_the_same_native_measure S hGeom
  obtain ⟨_,Ends,timeRead,_,_,_,hOpen',_,hSet,hTime,_⟩ :=
    OriginalASDHasItsActualSignedPhysicalEndCoordinates.the_original_asd_has_its_actual_signed_physical_end_coordinates S
  have hSets : Ends = nativeEndRegion G := by
    funext side
    ext q
    refine (hSet side q).trans ?_
    symm
    constructor
    · rintro ⟨z, ht, hp⟩
      have hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) :=
        fun h => q.property (hp ▸ h)
      exact ⟨z, hz, ht, Subtype.ext hp⟩
    · rintro ⟨z, hz, ht, rfl⟩
      exact ⟨z, ht, rfl⟩
  subst Ends
  obtain ⟨c',hCyl,_,_,_,_,_,offAxis,frame,hPoint,hFrameAt,hContinuous,hGram,hOriented⟩ :=
    OriginalASDEndProductHasItsActualContinuousSignedTangentSections.the_same_original_end_product_has_its_actual_continuous_signed_tangent_sections.{u,0}
      S hGeom (nativeEndRegion G) timeRead hOpen' hSet hTime
  have hc (side : Bool) (w : NativeEndCylinder K side) : c side w = c' side w := by
    apply Subtype.ext
    apply Subtype.ext
    exact ((hActual side).1 w).trans (hCyl side w).symm
  refine ⟨c,frame,hActual,hMP,hContinuous,hGram,hOriented,?_,?_⟩
  · intro side w p
    refine ⟨offAxis side w, ?_, ?_⟩
    · rw [hc]
      exact hPoint side w
    · intro i Kb b spatial v
      rw [hc]
      exact hFrameAt side w i
  let z := fun (side : Bool) (x : ℝ × EndBase K side) => c side (endTimeCylinder K side x)
  let j := fun side x => (z side x).val
  let N := uncutRealTimeProduct K ν
  have hUnit (side : Bool) (q : nativeEndRegion G side) (i : Fin 4) :
      g.tensor q.val (frame side q i) (frame side q i) ≤ 1 := by
    rw [hGram side q i i, ite_eq_left rfl]
  have hCoord (side : Bool) :=
    the_same_original_physical_tangent_fields_have_their_actual_measurable_metric_coordinates
      S hFrames ⟨nativeEndRegion G side,hOpen side⟩ 4 (fun i q => frame side q i) (hContinuous side)
  choose k hkm hkz hkg hkf _hkg' hkb using hCoord
  have hBound (side : Bool) (q : P) (i l : Fin 4) : |k side q i l| ≤ 1 :=
    hkb side (hUnit side) q i l
  let w2 (side : Bool) (i l : Fin 4) (q : P) (a : Fin 4 × Fin 4 × Fin 6) : ℝ :=
    k side q i a.1 * k side q l a.2.1 * skewSlot a.1 a.2.1 a.2.2
  let w3 (side : Bool) (i l m : Fin 4) (q : P) (a : Fin 4 × Fin 4 × Fin 4) : ℝ :=
    k side q i a.1 * k side q l a.2.1 * k side q m a.2.2
  have hAbs (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul ha hb (abs_nonneg _) zero_le_one
  have hB (side : Bool) (i l : Fin 4) :=
    end_l2_finite_row μ (nativeEndRegion G side) (N side) (j side) (hMP side) (w2 side i l)
      (fun a => ((hkm side i a.1).mul (hkm side l a.2.1)).mul measurable_const)
      (fun q a => hAbs _ _ (hAbs _ _ (hBound side q i a.1) (hBound side q l a.2.1))
        (abs_skewSlot a.1 a.2.1 a.2.2)) (fun a => a.2.2)
  have hJ (side : Bool) (i l m : Fin 4) :=
    end_l2_finite_row μ (nativeEndRegion G side) (N side) (j side) (hMP side) (w3 side i l m)
      (fun a => ((hkm side i a.1).mul (hkm side l a.2.1)).mul (hkm side m a.2.2))
      (fun q a => hAbs _ _ (hAbs _ _ (hBound side q i a.1) (hBound side q l a.2.1))
        (hBound side q m a.2.2)) id
  choose B hB using hB
  choose J hJ using hJ
  refine ⟨k,B,J,hkm,hBound,hkz,hkg,hkf,?_,?_,?_,?_⟩
  · intro v side i l
    exact hB side i l v
  · intro v side i l m
    exact hJ side i l m v
  · intro β hβ side i l
    have hRead := (hMP side).quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae (s := nativeEndRegion G side) hβ.coeFn_toLp)
    filter_upwards [hB side i l (hβ.toLp (read0 β)), hRead] with x hx hv
    change hβ.toLp (read0 β) (j side x) = read0 β (j side x) at hv
    rw [hx,hv]
    let q := z side x
    rw [hkf side q i,hkf side q l]
    show (∑ a : Fin 4 × Fin 4 × Fin 6, w2 side i l q.val a * read0 β q.val a.2.2) =
      (β q.val).toContinuousMultilinearMap ![
        ∑ a, k side q.val i a • e q.val a, ∑ a, k side q.val l a • e q.val a]
    change _ = (β q.val).toContinuousMultilinearMap.toMultilinearMap ![
      ∑ a, k side q.val i a • e q.val a, ∑ a, k side q.val l a • e q.val a]
    rw [eval_pair_sum]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change _ = k side q.val i a * k side q.val l b * β q.val ![e q.val a,e q.val b]
    rw [ordered_pair_expands]
    simp only [Finset.mul_sum, w2, read0, skewSlot, mul_assoc]
  · intro β hSmooth hβ side i l m
    have hRead := (hMP side).quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae (s := nativeEndRegion G side) hβ.coeFn_toLp)
    filter_upwards [hJ side i l m (hβ.toLp (read1 β)), hRead] with x hx hv
    change hβ.toLp (read1 β) (j side x) = read1 β (j side x) at hv
    rw [hx,hv]
    let q := z side x
    let T : (TangentSpace (𝓡 4) q.val) [×3]→L[ℝ] ℝ :=
      FirstCovariantTensor.firstTensor (n := 4) (M := P) (p := 2)
        ℝ g Dref (fun y => (β y).toContinuousMultilinearMap) hSmooth q.val
    have hT (v : Fin 3 → TangentSpace (𝓡 4) q.val) :
        T v = CovariantSobolev.jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1 q.val v :=
      congrFun (FirstCovariantTensor.firstTensor_full_value (n := 4) (M := P) (p := 2)
        ℝ g Dref (fun y => (β y).toContinuousMultilinearMap) hSmooth q.val) v
    have hCoeff (a b c : Fin 4) : read1 β q.val (a,b,c) =
        T ![e q.val a,e q.val b,e q.val c] := by
      change CovariantSobolev.jetAt ℝ g Dref (fun y => (β y).toContinuousMultilinearMap) 1 q.val
        ![e q.val a,e q.val b,e q.val c] = _
      exact (hT _).symm
    change (∑ a : Fin 4 × Fin 4 × Fin 4, w3 side i l m q.val a * read1 β q.val a) =
      CovariantSobolev.jetAt ℝ g Dref (fun q => (β q).toContinuousMultilinearMap) 1 q.val
        ![frame side q i,frame side q l,frame side q m]
    calc
      _ = tripleEval (fun a b c => T ![e q.val a,e q.val b,e q.val c])
          (k side q.val i) (k side q.val l) (k side q.val m) := by
        simp only [Fintype.sum_prod_type, tripleEval, w3, hCoeff]
      _ = T ![frame side q i,frame side q l,frame side q m] := by
        rw [hkf side q i,hkf side q l,hkf side q m]
        exact (eval_triple_sum T (k side q.val i) (k side q.val l)
          (k side q.val m) (e q.val) (e q.val) (e q.val)).symm
      _ = _ := hT _

end KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows
