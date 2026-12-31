import KnotHolonomy.ProofExecution20261113.OriginalASDRawEndSpeedHasItsActualContinuousPhysicalSlices
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalVaryingOutgoingStartDescendsContinuously
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter MeasureTheory Topology Bundle Manifold
open scoped _root_.Topology InnerProductSpace ENNReal Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open FloerGeometricContracts FloerCriticalContracts FloerPerturbations BoundaryFloerGauge
open OriginalVaryingOutgoingStartDescendsContinuously

attribute [local instance] LieRing.ofAssociativeRing

universe u

private theorem strongTailBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r₀ : ℝ) (a da : ℝ → H) (ha : Continuous a) (hda : Continuous da)
    (hD : ∀ t, r₀ < t → HasDerivAt a (da t) t)
    (hA : IntegrableOn (fun t => ‖a t‖ ^ 2) (Ioi r₀))
    (hDA : IntegrableOn (fun t => ‖da t‖ ^ 2) (Ioi r₀)) :
    Tendsto a atTop (𝓝 0) ∧
    (∀ r, r₀ < r → ‖a r‖ ^ 2 ≤ ∫ t in Ioi r, (‖a t‖ ^ 2 + ‖da t‖ ^ 2)) := by
  let E := fun t => ‖a t‖ ^ 2 + ‖da t‖ ^ 2
  let d := fun t => ⟪da t, a t⟫_ℝ + ⟪a t, da t⟫_ℝ
  have hE : IntegrableOn E (Ioi r₀) := hA.add hDA
  have hdcont : Continuous d := ((hda.inner (𝕜 := ℝ) ha).add (ha.inner (𝕜 := ℝ) hda))
  have hBound (t : ℝ) : ‖d t‖ ≤ E t := by
    calc
      ‖d t‖ ≤ ‖⟪da t, a t⟫_ℝ‖ + ‖⟪a t, da t⟫_ℝ‖ := norm_add_le _ _
      _ ≤ ‖da t‖ * ‖a t‖ + ‖a t‖ * ‖da t‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ E t := by
        dsimp [E]
        nlinarith only [sq_nonneg (‖a t‖ - ‖da t‖)]
  have hd : IntegrableOn d (Ioi r₀) :=
    hE.mono' hdcont.aestronglyMeasurable (Eventually.of_forall hBound)
  have hDeriv (t : ℝ) (ht : r₀ < t) : HasDerivAt (fun s => ‖a s‖ ^ 2) (d t) t := by
    simpa only [real_inner_self_eq_norm_sq, d, add_comm] using (hD t ht).inner ℝ (hD t ht)
  have hlim : Tendsto (fun t => ‖a t‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t ht => hDeriv t ht) hd hA
  have hlimA : Tendsto a atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨R,hR⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (sq_pos_of_pos hε)))
    refine ⟨R, fun t ht => ?_⟩
    rw [dist_zero_right]
    have ht' : ‖a t‖ ^ 2 < ε ^ 2 := hR t ht
    by_contra! h
    nlinarith only [ht', mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg (a t)) hε.le)]
  refine ⟨hlimA, fun r hr => ?_⟩
  have hdr : IntegrableOn d (Ioi r) := hd.mono_set (Ioi_subset_Ioi hr.le)
  have hEr : IntegrableOn E (Ioi r) := hE.mono_set (Ioi_subset_Ioi hr.le)
  have hFTC : (∫ t in Ioi r, d t) = 0 - ‖a r‖ ^ 2 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => hDeriv t (hr.trans_le ht)) hdr hlim
  have hM : (∫ t in Ioi r, -d t) ≤ ∫ t in Ioi r, E t := by
    apply setIntegral_mono_on hdr.neg hEr measurableSet_Ioi
    intro t _
    have h := hBound t
    rw [Real.norm_eq_abs] at h
    exact (neg_le_abs _).trans h
  rw [integral_neg, hFTC] at hM
  simpa only [zero_sub, neg_neg, E] using hM

/-- Full physical spatial one-form coordinates in the same oriented cone frame,
with the original Hilbert trace metric on each SU(2) adjoint coefficient. -/
abbrev NativeBodySliceFiber := PiLp 2 (fun _ : Fin 3 => SU2HilbertTrace.HilbertSU2)

def normalizedNativeBodySlice
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a))
    (t : Completion.PositiveTime) (ht : 1 < t.val)
    (y : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) true)) :
    NativeBodySliceFiber :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    let w := patchedConeFrame (ASDGeometry.endKnot (K := K) true) (ν : ℝ) 1 y i
    SU2HilbertTrace.toActual.symm
      ⟨(R.connection true t ht).val y w - (S.boundary true).val y w,
        su2.sub_mem ((R.connection true t ht).property.1 y w) ((S.boundary true).property.1 y w)⟩)

def ExpectedWholeB2750 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let Times := ↥(Ioi (1 : ℝ))
    let Y := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)
    let Cyl := fun e => Y e × Times
    let μY := fun e => patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)
    let μT := (volume : Measure ℝ).comap (Subtype.val : Times → ℝ)
    let eMap := fun e => ASDGeometry.openEndMap (d := disk) e
    S.GeometryConditions →
    ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : eMap e z ∉ range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : eMap e z ∉ range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e), (((cyl e p).val : P).val : Completion.Ambient disk) =
          eMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) ((μY e).prod μT) =
          S.measure.restrict (region e)) ∧
        ∀ (a : CobordismPerturbations.ConnectionCore S),
          ∃ Rbody : CobordismPerturbations.EndRestrictionOutput S
              (CobordismPerturbations.coreConnection S a),
            ∀ (entry : ℝ), 1 ≤ entry →
            let H := Lp NativeBodySliceFiber 2 (μY true)
            let σ := (volume : Measure ℝ).restrict (Ioi entry)
            let cut := {q : P | q ∈ region true ∧ readTime true q ∈ Ioi entry}
            ∀ (field : Bool → Lp NativeBodySliceFiber 2 (S.measure.restrict cut))
              (profile : Bool → ℝ × Y true → NativeBodySliceFiber) (A Dt : ℝ → H),
              (∀ (t : Completion.PositiveTime) (ht : 1 < t.val), entry < t.val →
                ∀ y : Y true, profile false (t.val,y) = normalizedNativeBodySlice S a Rbody t ht y) →
              (∀ b (p : Cyl true), entry < p.2.val →
                profile b (p.2.val,p.1) = field b (cyl true p).val) →
              Continuous A → Continuous Dt →
              (∀ t, entry < t → HasDerivAt A (Dt t) t) →
              (∀ t, entry < t → (fun y : Y true => A t y) =ᵐ[μY true] fun y => profile false (t,y)) →
              (∀ᵐ t ∂σ, (fun y : Y true => Dt t y) =ᵐ[μY true] fun y => profile true (t,y)) →
              ∃ U : Bool → Lp H 2 σ,
                ((fun t => U false t) =ᵐ[σ] A) ∧ ((fun t => U true t) =ᵐ[σ] Dt) ∧
                (∀ b, ‖U b‖ = ‖field b‖) ∧
                (∀ (t : Completion.PositiveTime) (ht : 1 < t.val), entry < t.val →
                    (fun y : Y true => A t.val y) =ᵐ[μY true] normalizedNativeBodySlice S a Rbody t ht) ∧
                (∀ r s, entry < r → r ≤ s → A s - A r = ∫ t in r..s, Dt t) ∧
                Tendsto A atTop (𝓝 0) ∧
                (∀ r, entry < r → ‖A r‖ ^ 2 ≤ ∫ t in Ioi r, (‖A t‖ ^ 2 + ‖Dt t‖ ^ 2))

set_option maxHeartbeats 7000000 in
/-- At the original measured outgoing end, the actual normalized spatial
connection slice has its strong physical L2 trace limit under the same
two physical L2 rows and actual H-valued time differentiation. -/
theorem the_same_native_physical_body_end_has_its_actual_strong_l2_trace : ExpectedWholeB2750.{u} := by
  unfold ExpectedWholeB2750
  intro K disk ν omega S G P Times Y Cyl μY μT eMap hGeom region readTime hOpen hR hTime
  letI : MeasurableSpace P := borel P
  obtain ⟨cyl, hCoord, hTimeRead, hMeasure, _, _, _, _, hTape⟩ :=
    OriginalASDRawEndSpeedHasItsActualContinuousPhysicalSlices.the_same_original_raw_end_speed_has_its_actual_continuous_physical_slices.{u,0}
      S hGeom region readTime hOpen hR hTime
  refine ⟨cyl, hCoord, hTimeRead, hMeasure, ?_⟩
  intro a
  obtain ⟨Rbody, _⟩ :=
    OriginalASDPerturbedCoreHasItsActualEndRestrictions.the_original_perturbed_core_has_its_actual_end_restrictions S hGeom a
  refine ⟨Rbody, ?_⟩
  intro entry hEntry H σ cut field profile A Dt hExact hRaw hA hDt hD hSlice hDtSlice
  let X := ULift.{u} Bool
  letI : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := ⟨rfl⟩
  let V : X → ℝ → H := fun x => if x.down then Dt else A
  have hVC (x : X) : Continuous (V x) := by
    cases h : x.down <;> simp [V, h, hA, hDt]
  have hVA (x : X) : ∀ᵐ t ∂σ, ∀ᵐ y ∂μY true, V x t y = profile x.down (t,y) := by
    cases h : x.down
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have he : ∀ᵐ y ∂μY true, A t y = profile false (t,y) := hSlice t ht
      simpa only [V, h, Bool.false_eq_true, ite_false] using he
    · filter_upwards [hDtSlice] with t ht
      have he : ∀ᵐ y ∂μY true, Dt t y = profile true (t,y) := ht
      simpa only [V, h, ite_true] using he
  obtain ⟨_, U, hRead, _, hNorm, _⟩ :=
    hTape true entry hEntry NativeBodySliceFiber X (fun x => field x.down) (fun x => profile x.down)
      V (continuous_of_discreteTopology) (fun x => hRaw x.down) hVC hVA
  let L : Bool → Lp H 2 σ := fun b => U (ULift.up b)
  have hLA : (fun t => L false t) =ᵐ[σ] A := by simpa [L,V,σ] using hRead (ULift.up false)
  have hLD : (fun t => L true t) =ᵐ[σ] Dt := by simpa [L,V,σ] using hRead (ULift.up true)
  have hMemA : MemLp A 2 σ := (Lp.memLp (L false)).ae_eq hLA
  have hMemD : MemLp Dt 2 σ := (Lp.memLp (L true)).ae_eq hLD
  obtain ⟨hLimit,hBound⟩ := strongTailBound entry A Dt hA hDt hD
    ((memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hMemA)
    ((memLp_two_iff_integrable_sq_norm hDt.aestronglyMeasurable).mp hMemD)
  refine ⟨L, hLA, hLD, fun b => hNorm (ULift.up b), ?_, ?_, hLimit, hBound⟩
  · intro t ht hr
    exact (hSlice t.val hr).trans (Eventually.of_forall (hExact t ht hr))
  · intro r s hr hrs
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hDt.intervalIntegrable r s)
    intro t ht
    have hx : t ∈ Icc r s := by simpa only [uIcc_of_le hrs] using ht
    exact hD t (hr.trans_le hx.1)

def ExpectedCompactReceiverB2750 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    let Y := ASDGeometry.endKnot (K := K) true
    ∀ (ell k : ℕ) (hn : (ν : ℝ) ≠ 0) (A : SmoothConnection Y)
      (B : BoundaryRealizationData Y ν ell hn A k) (V : TotalGradientOutput Y ν ell hn A k B)
      (pi : Perturbation) (C R : OriginalCriticalConfiguration Y ν ell hn A k B pi)
      (c : FloerGeometricContracts.Core Y ν ell hn A k),
      (c : FloerGeometricContracts.Configuration Y ν ell hn A k) = C.val →
      FloerGeometricContracts.coreConnection A c.val = S.boundary true →
      ∀ (a : CobordismPerturbations.ConnectionCore S) (H : Set (Completion.Ambient d)),
        IsCompact H →
        (∀ z : ASDGeometry.Complement S.completion, z.val ∉ H → a.val.val z = 0) →
        ∀ (b₀ b : OriginalVaryingRight (V := V) R), rawStart R b₀ = C → projectRight R b₀ = projectRight R b →
          ∃ (Rbody : CobordismPerturbations.EndRestrictionOutput S
              (CobordismPerturbations.coreConnection S a)) (T : ℝ),
            1 < T ∧
            (∀ (r : Completion.PositiveTime), T ≤ r.val → ∀ hr : 1 < r.val,
              ∀ y, normalizedNativeBodySlice S a Rbody r hr y = 0) ∧
            startClass R (projectRight R b) =
              originalGaugeClass Y ν ell hn A k (c : FloerGeometricContracts.Configuration Y ν ell hn A k)

set_option maxHeartbeats 4000000 in
theorem the_same_literal_body_zero_read_matches_the_actual_right_start : ExpectedCompactReceiverB2750.{u} := by
  intro K d ν omega S hGeom Y ell k hn A B V pi C R c hc hcr a H hH hSupp b₀ b hb hOrbit
  obtain ⟨Rbody,T,hT,hTail,hStart,_⟩ :=
    the_same_compact_body_read_survives_the_actual_right_start_orbit
      S hGeom ell k hn A B V pi C R c hc hcr a H hH hSupp b₀ b hb hOrbit
  refine ⟨Rbody,T,hT,?_,hStart⟩
  intro r hr hr' y
  have h := (hTail r hr hr').trans hcr
  ext i
  simp [normalizedNativeBodySlice, h]
  apply Subtype.ext
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalBodyEndHasItsActualStrongL2Trace
