import KnotHolonomy.ProofExecution20261113.OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows
import KnotHolonomy.ProofExecution20261113.OriginalScalarMixedEndHasItsActualWeakTimeCells
import KnotHolonomy.ProofExecution20261113.OriginalTheScalarProductReadGivesEveryOpenTimeSlice
import KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeCutoffsHaveTheirSameFullAxisLocalizationData

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice (AxialLength)
open OriginalASDLinearizationToNativeFredholm (actualFarAmbient actualFarAmbient_iff_end_coordinates)
open ASDSectors
set_option maxHeartbeats 48000000

open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)

namespace KnotHolonomy.ProofExecution20261113.OriginalCommonSignedEndFramesReadTheEntireScalarCore

universe u

/-- Transfer a physical scalar row through a choice of representative, including
its squared integral. There is no finiteness assumption on the cylinder. -/
private theorem square_of_row {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    (v : Lp ℝ 2 ρ) (f : Ω → ℝ) (h : ∀ᵐ w ∂ρ, v w = f w) :
    Integrable (fun w => f w ^ 2) ρ ∧ (∫ w, f w ^ 2 ∂ρ) = ‖v‖ ^ 2 := by
  have he : (fun w => ‖v w‖ ^ 2) =ᵐ[ρ] fun w => f w ^ 2 := by
    filter_upwards [h] with w hw
    rw [hw, Real.norm_eq_abs, sq_abs]
  have hi : Integrable (fun w => ‖v w‖ ^ 2) ρ :=
    (Lp.memLp v).integrable_norm_pow (by norm_num)
  refine ⟨hi.congr he, ?_⟩
  calc
    (∫ w, f w ^ 2 ∂ρ) = ∫ w, ‖v w‖ ^ 2 ∂ρ := integral_congr_ae he.symm
    _ = ∫ w, inner ℝ (v w) (v w) ∂ρ := by simp only [real_inner_self_eq_norm_sq]
    _ = inner ℝ v v := (L2.inner_def v v).symm
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

/-- The indexing set can also be the product of the spatial and mixed indices.
Each row may have a different exceptional set. -/
private theorem square_sum_of_rows {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {ρ : Measure Ω} (v : ι → Lp ℝ 2 ρ) (f : ι → Ω → ℝ)
    (h : ∀ i, ∀ᵐ w ∂ρ, v i w = f i w) :
    Integrable (fun w => ∑ i, f i w ^ 2) ρ ∧
      (∫ w, ∑ i, f i w ^ 2 ∂ρ) = ∑ i, ‖v i‖ ^ 2 := by
  have hi (i : ι) : Integrable (fun w => f i w ^ 2) ρ :=
    (square_of_row (v i) (f i) (h i)).1
  have he (i : ι) : (∫ w, f i w ^ 2 ∂ρ) = ‖v i‖ ^ 2 :=
    (square_of_row (v i) (f i) (h i)).2
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  calc
    (∫ w, ∑ i, f i w ^ 2 ∂ρ) = ∑ i, ∫ w, f i w ^ 2 ∂ρ :=
      integral_finsetSum _ (fun i _ => hi i)
    _ = ∑ i, ‖v i‖ ^ 2 := Finset.sum_congr rfl fun i _ => he i

/-- Localize a sum of row energies to an arbitrary piece of the product.
The sum can be formed using the physical functions or any L² representatives. -/
private theorem local_row_energy {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {ρ : Measure Ω} (v : ι → Lp ℝ 2 ρ) (f : ι → Ω → ℝ)
    (h : ∀ i, ∀ᵐ w ∂ρ, v i w = f i w) (s : Set Ω) :
    (∫ w in s, ∑ i, f i w ^ 2 ∂ρ) = (∑ i, ∫ w in s, v i w ^ 2 ∂ρ) ∧
    (∫ w in s, ∑ i, f i w ^ 2 ∂ρ) ≤ ∑ i, ‖v i‖ ^ 2 := by
  have hi (i : ι) : Integrable (fun w => f i w ^ 2) (ρ.restrict s) :=
    (square_of_row (v i) (f i) (h i)).1.restrict
  have he (i : ι) : (∫ w in s, f i w ^ 2 ∂ρ) = ∫ w in s, v i w ^ 2 ∂ρ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (h i)] with w hw
    exact congrArg (fun t : ℝ => t ^ 2) hw.symm
  have hsum := square_sum_of_rows v f h
  have hn : ∀ᵐ w ∂ρ, 0 ≤ ∑ i, f i w ^ 2 :=
    Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · calc
      (∫ w in s, ∑ i, f i w ^ 2 ∂ρ) = ∑ i, ∫ w in s, f i w ^ 2 ∂ρ :=
        integral_finsetSum _ (fun i _ => hi i)
      _ = _ := Finset.sum_congr rfl fun i _ => he i
  · calc
      (∫ w in s, ∑ i, f i w ^ 2 ∂ρ) ≤ ∫ w, ∑ i, f i w ^ 2 ∂ρ :=
        setIntegral_le_integral hsum.1 hn
      _ = _ := hsum.2

/-- Split the first jet into temporal and spatial parts before restricting.
No density of compactly supported fields on the cylinder is required. -/
private theorem local_derivative_energy {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} (t y : Ω → ℝ)
    (ht : Integrable t ρ) (hy : Integrable y ρ)
    (ht₀ : ∀ w, 0 ≤ t w) (hy₀ : ∀ w, 0 ≤ y w)
    (s : Set Ω) (hs : MeasurableSet s) :
    (∫ w in s, t w + y w ∂ρ) = (∫ w in s, t w ∂ρ) + (∫ w in s, y w ∂ρ) ∧
    (∫ w in s, t w + y w ∂ρ) + (∫ w in sᶜ, t w + y w ∂ρ) =
      (∫ w, t w ∂ρ) + (∫ w, y w ∂ρ) ∧
    (∫ w in s, t w + y w ∂ρ) ≤ (∫ w, t w ∂ρ) + (∫ w, y w ∂ρ) := by
  have hi : Integrable (fun w => t w + y w) ρ := ht.add hy
  have hn : ∀ᵐ w ∂ρ, 0 ≤ t w + y w :=
    Eventually.of_forall fun w => add_nonneg (ht₀ w) (hy₀ w)
  refine ⟨integral_add ht.restrict hy.restrict, ?_, ?_⟩
  · exact (integral_add_compl hs hi).trans (integral_add ht hy)
  · exact (setIntegral_le_integral hi hn).trans_eq (integral_add ht hy)

/-- The choice of a simultaneous system of end coordinates fixes the product
classes uniquely even if later trace constructions use their own versions. -/
private theorem unique_row_family {Ω ι : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    (v u : ι → Lp ℝ 2 ρ) (f : ι → Ω → ℝ)
    (hv : ∀ i, ∀ᵐ w ∂ρ, v i w = f i w)
    (hu : ∀ i, ∀ᵐ w ∂ρ, u i w = f i w) :
    v = u := by
  funext i
  apply Lp.ext
  filter_upwards [hv i, hu i] with w hw hw'
  exact hw.trans hw'.symm

theorem common_signed_end_frames_read_the_entire_scalar_core :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), ActualSourceFrameReads S → S.GeometryConditions →
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
    (frame : ∀ (side : Bool) (p : nativeEndRegion G side),
      Fin 4 → TangentSpace (𝓡 4) p.val),
    (∀ side, ActualUncutEndRead S side (c side)) ∧
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
    (∀ side,
      let q := fun w : ℝ × EndBase K side => (c side (endTimeCylinder K side w)).val;
      let ρ := AxialLength.prod (endBaseVolume K ν side);
      MeasurePreserving q ρ (μ.restrict (nativeEndRegion G side))) ∧
    (∀ side i, Continuous (fun p : nativeEndRegion G side =>
      (⟨p.val,frame side p i⟩ : TangentBundle (𝓡 4) P))) ∧
    (∀ side (p : nativeEndRegion G side) (i k : Fin 4),
      g.tensor p.val (frame side p i) (frame side p k) = if i = k then 1 else 0) ∧
    (∀ side (p : nativeEndRegion G side), 0 < ASDGeometry.orientationForm G p.val (frame side p)) ∧
    ∀ (side : Bool) (β : Core),
        let ρ := AxialLength.prod (endBaseVolume K ν side);
        let point := fun w : ℝ × EndBase K side => c side (endTimeCylinder K side w);
        let f := fun (i : Fin 3) t y =>
          β.val (point (t,y)).val ![frame side (point (t,y)) 0,frame side (point (t,y)) i.succ];
        let j := fun (i : Fin 3) t y =>
          jetAt ℝ g Dref (tensor β.val) 1 (point (t,y)).val
            ![frame side (point (t,y)) 0,frame side (point (t,y)) 0,
              frame side (point (t,y)) i.succ];
        let d := fun (k i : Fin 3) t y =>
          jetAt ℝ g Dref (tensor β.val) 1 (point (t,y)).val
            ![frame side (point (t,y)) k.succ,frame side (point (t,y)) 0,
              frame side (point (t,y)) i.succ];
        ∃ (P₀ P₁ : Fin 3 → Lp ℝ 2 ρ) (PY : Fin 3 → Fin 3 → Lp ℝ 2 ρ),
          (∀ i, ∀ᵐ w ∂ρ, P₀ i w = f i w.1 w.2) ∧
          (∀ i, ∀ᵐ w ∂ρ, P₁ i w = j i w.1 w.2) ∧
          (∀ k i, ∀ᵐ w ∂ρ, PY k i w = d k i w.1 w.2) ∧
          (∀ᵐ w ∂ρ,
            (∀ i, P₀ i w = f i w.1 w.2) ∧
            (∀ i, P₁ i w = j i w.1 w.2) ∧
            (∀ k i, PY k i w = d k i w.1 w.2)) ∧
          (∀ (Q₀ Q₁ : Fin 3 → Lp ℝ 2 ρ) (QY : Fin 3 → Fin 3 → Lp ℝ 2 ρ),
            (∀ i, ∀ᵐ w ∂ρ, Q₀ i w = f i w.1 w.2) →
            (∀ i, ∀ᵐ w ∂ρ, Q₁ i w = j i w.1 w.2) →
            (∀ k i, ∀ᵐ w ∂ρ, QY k i w = d k i w.1 w.2) →
            Q₀ = P₀ ∧ Q₁ = P₁ ∧ QY = PY) ∧
          let F₀ := fun w : ℝ × EndBase K side => ∑ i, f i w.1 w.2 ^ 2;
          let F₁ := fun w : ℝ × EndBase K side => ∑ i, j i w.1 w.2 ^ 2;
          let FY := fun w : ℝ × EndBase K side =>
            ∑ ki : Fin 3 × Fin 3, d ki.1 ki.2 w.1 w.2 ^ 2;
          Integrable F₀ ρ ∧ Integrable F₁ ρ ∧ Integrable FY ρ ∧
          (∫ w, F₀ w ∂ρ) = (∑ i, ‖P₀ i‖ ^ 2) ∧
          (∫ w, F₁ w ∂ρ) = (∑ i, ‖P₁ i‖ ^ 2) ∧
          (∫ w, FY w ∂ρ) = (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
          Integrable (fun w => F₁ w + FY w) ρ ∧
          (∫ w, F₁ w + FY w ∂ρ) =
            (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
          ∀ s : Set (ℝ × EndBase K side), MeasurableSet s →
            (∫ w in s, F₀ w ∂ρ) = (∑ i, ∫ w in s, P₀ i w ^ 2 ∂ρ) ∧
            (∫ w in s, F₀ w ∂ρ) ≤ (∑ i, ‖P₀ i‖ ^ 2) ∧
            (∫ w in s, F₁ w ∂ρ) = (∑ i, ∫ w in s, P₁ i w ^ 2 ∂ρ) ∧
            (∫ w in s, FY w ∂ρ) =
              (∑ ki : Fin 3 × Fin 3, ∫ w in s, PY ki.1 ki.2 w ^ 2 ∂ρ) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) =
              (∫ w in s, F₁ w ∂ρ) + (∫ w in s, FY w ∂ρ) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) + (∫ w in sᶜ, F₁ w + FY w ∂ρ) =
              (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) ≤
              (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) := by
  intro K disk ν omega S hF hG G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ V₂ V₃ F e Dref tensor hodge readZero readOne Core
  obtain ⟨c, frame, hactual, hpres, hcont, horth, hpos, hsigned,
    _coeff, B, J, _hmeas, _hbound, _hout, _hcoeff, _hexpand, _hB, _hJ,
    hvalue, hjet⟩ :=
    OriginalSelectedScalarGraphCoreHasItsActualSignedEndRows.the_same_selected_scalar_graph_core_has_its_actual_signed_end_rows
      S hF hG
  have hframe (side : Bool) : SameSignedEndFrame S side (c side) (frame side) := by
    intro w
    exact hsigned side w
  have hmeasure (side : Bool) :
      MeasurePreserving
        (fun w : ℝ × EndBase K side => (c side (endTimeCylinder K side w)).val)
        (AxialLength.prod (endBaseVolume K ν side))
        (μ.restrict (nativeEndRegion G side)) :=
    hpres side
  refine ⟨c, frame, hactual, hframe, hmeasure, hcont, horth, hpos, ?_⟩
  intro side β ρ point f j d
  have hsmooth : SmoothTensor ℝ (tensor β.val) := β.property.2.1
  have hzero : MemLp (readZero β.val) 2 μ := β.property.2.2.2.2.1
  have hone : MemLp (readOne β.val) 2 μ := β.property.2.2.2.2.2
  let v₀ := hzero.toLp (readZero β.val)
  let v₁ := hone.toLp (readOne β.val)
  -- The time vector in slot zero is already signed. In particular the
  -- temporal derivative has two zero slots, whereas the spatial jet has one.
  let P₀ : Fin 3 → Lp ℝ 2 ρ := fun i => B side 0 i.succ v₀
  let P₁ : Fin 3 → Lp ℝ 2 ρ := fun i => J side 0 0 i.succ v₁
  let PY : Fin 3 → Fin 3 → Lp ℝ 2 ρ := fun k i => J side k.succ 0 i.succ v₁
  have p0 (i : Fin 3) : ∀ᵐ w ∂ρ, P₀ i w = f i w.1 w.2 :=
    hvalue β.val hzero side 0 i.succ
  have p1 (i : Fin 3) : ∀ᵐ w ∂ρ, P₁ i w = j i w.1 w.2 :=
    hjet β.val hsmooth hone side 0 0 i.succ
  have py (k i : Fin 3) : ∀ᵐ w ∂ρ, PY k i w = d k i w.1 w.2 :=
    hjet β.val hsmooth hone side k.succ 0 i.succ
  have hall : ∀ᵐ w ∂ρ,
      (∀ i, P₀ i w = f i w.1 w.2) ∧
      (∀ i, P₁ i w = j i w.1 w.2) ∧
      (∀ k i, PY k i w = d k i w.1 w.2) := by
    have h₀ : ∀ᵐ w ∂ρ, ∀ i, P₀ i w = f i w.1 w.2 :=
      ae_all_iff.mpr p0
    have h₁ : ∀ᵐ w ∂ρ, ∀ i, P₁ i w = j i w.1 w.2 :=
      ae_all_iff.mpr p1
    have hY : ∀ᵐ w ∂ρ, ∀ k i, PY k i w = d k i w.1 w.2 :=
      ae_all_iff.mpr fun k => ae_all_iff.mpr (py k)
    filter_upwards [h₀, h₁, hY] with w hw₀ hw₁ hwY
    exact ⟨hw₀, hw₁, hwY⟩
  refine ⟨P₀, P₁, PY, p0, p1, py, hall, ?_, ?_⟩
  · intro Q₀ Q₁ QY hQ₀ hQ₁ hQY
    have h₀ : Q₀ = P₀ :=
      unique_row_family Q₀ P₀ (fun i w => f i w.1 w.2) hQ₀ p0
    have h₁ : Q₁ = P₁ :=
      unique_row_family Q₁ P₁ (fun i w => j i w.1 w.2) hQ₁ p1
    have hY : QY = PY := by
      funext k
      exact unique_row_family (QY k) (PY k)
        (fun i w => d k i w.1 w.2) (hQY k) (py k)
    exact ⟨h₀, h₁, hY⟩
  intro F₀ F₁ FY
  have hz : Integrable F₀ ρ ∧ (∫ w, F₀ w ∂ρ) = ∑ i, ‖P₀ i‖ ^ 2 :=
    square_sum_of_rows P₀ (fun i w => f i w.1 w.2) p0
  have ht : Integrable F₁ ρ ∧ (∫ w, F₁ w ∂ρ) = ∑ i, ‖P₁ i‖ ^ 2 :=
    square_sum_of_rows P₁ (fun i w => j i w.1 w.2) p1
  have hy : Integrable FY ρ ∧
      (∫ w, FY w ∂ρ) = ∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2 :=
    square_sum_of_rows (fun ki : Fin 3 × Fin 3 => PY ki.1 ki.2)
      (fun ki w => d ki.1 ki.2 w.1 w.2) (fun ki => py ki.1 ki.2)
  refine ⟨hz.1, ht.1, hy.1, hz.2, ht.2, hy.2, ht.1.add hy.1, ?_, ?_⟩
  · calc
      (∫ w, F₁ w + FY w ∂ρ) = (∫ w, F₁ w ∂ρ) + ∫ w, FY w ∂ρ :=
        integral_add ht.1 hy.1
      _ = _ := congrArg₂ (· + ·) ht.2 hy.2

  intro s hs
  have hzLocal := local_row_energy P₀ (fun i w => f i w.1 w.2) p0 s
  have htLocal := local_row_energy P₁ (fun i w => j i w.1 w.2) p1 s
  have hyLocal := local_row_energy (fun ki : Fin 3 × Fin 3 => PY ki.1 ki.2)
    (fun ki w => d ki.1 ki.2 w.1 w.2) (fun ki => py ki.1 ki.2) s
  have htPos (w : ℝ × EndBase K side) : 0 ≤ F₁ w :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hyPos (w : ℝ × EndBase K side) : 0 ≤ FY w :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hsplit, hpartition, hbound⟩ :=
    local_derivative_energy F₁ FY ht.1 hy.1 htPos hyPos s hs
  have hwhole :
      (∫ w, F₁ w ∂ρ) + (∫ w, FY w ∂ρ) =
        (∑ i, ‖P₁ i‖ ^ 2) + ∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2 :=
    congrArg₂ (· + ·) ht.2 hy.2
  exact ⟨hzLocal.1, hzLocal.2, htLocal.1, hyLocal.1, hsplit,
    hpartition.trans hwhole, hbound.trans_eq hwhole⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), ActualSourceFrameReads S → S.GeometryConditions →
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let V₂ := EuclideanSpace ℝ (Fin 6);
  let V₃ := EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4);
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let hodge := fun (β : F) (q : P) => ASDGeometry.hodgeAt G g q (β q);
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : V₂);
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : V₃);
  let Core := {β : F //
    (∀ q, hodge β q = β q) ∧
    CovariantSobolev.SmoothTensor ℝ (tensor β) ∧
    (∃ Q : Set M, IsCompact Q ∧ ∀ q : P, q.val ∉ Q → β q = 0) ∧
    (∀ s : Completion.Surface disk,
      let chart := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν chart;
      ∃ lift : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
        ContDiffOn ℝ ∞ lift U ∧
        (∀ z : ASDAdjoint.OffAxisSource ν chart, ∀ v : Fin 2 → Model 4,
          lift z.val v = β (ASDAdjoint.coverPoint ν chart z)
            (fun i => ASDAdjoint.coverTangent ν chart z (v i))) ∧
        ∀ (a : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
          lift (ASDAdjoint.deckCoordinates ν a z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = lift z v) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ};
  ∃ (c : ∀ side : Bool, NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion G side))
    (frame : ∀ (side : Bool) (p : nativeEndRegion G side),
      Fin 4 → TangentSpace (𝓡 4) p.val),
    (∀ side, ActualUncutEndRead S side (c side)) ∧
    (∀ side, SameSignedEndFrame S side (c side) (frame side)) ∧
    (∀ side,
      let q := fun w : ℝ × EndBase K side => (c side (endTimeCylinder K side w)).val;
      let ρ := AxialLength.prod (endBaseVolume K ν side);
      MeasurePreserving q ρ (μ.restrict (nativeEndRegion G side))) ∧
    (∀ side i, Continuous (fun p : nativeEndRegion G side =>
      (⟨p.val,frame side p i⟩ : TangentBundle (𝓡 4) P))) ∧
    (∀ side (p : nativeEndRegion G side) (i k : Fin 4),
      g.tensor p.val (frame side p i) (frame side p k) = if i = k then 1 else 0) ∧
    (∀ side (p : nativeEndRegion G side), 0 < ASDGeometry.orientationForm G p.val (frame side p)) ∧
    ∀ (side : Bool) (β : Core),
        let ρ := AxialLength.prod (endBaseVolume K ν side);
        let point := fun w : ℝ × EndBase K side => c side (endTimeCylinder K side w);
        let f := fun (i : Fin 3) t y =>
          β.val (point (t,y)).val ![frame side (point (t,y)) 0,frame side (point (t,y)) i.succ];
        let j := fun (i : Fin 3) t y =>
          jetAt ℝ g Dref (tensor β.val) 1 (point (t,y)).val
            ![frame side (point (t,y)) 0,frame side (point (t,y)) 0,
              frame side (point (t,y)) i.succ];
        let d := fun (k i : Fin 3) t y =>
          jetAt ℝ g Dref (tensor β.val) 1 (point (t,y)).val
            ![frame side (point (t,y)) k.succ,frame side (point (t,y)) 0,
              frame side (point (t,y)) i.succ];
        ∃ (P₀ P₁ : Fin 3 → Lp ℝ 2 ρ) (PY : Fin 3 → Fin 3 → Lp ℝ 2 ρ),
          (∀ i, ∀ᵐ w ∂ρ, P₀ i w = f i w.1 w.2) ∧
          (∀ i, ∀ᵐ w ∂ρ, P₁ i w = j i w.1 w.2) ∧
          (∀ k i, ∀ᵐ w ∂ρ, PY k i w = d k i w.1 w.2) ∧
          (∀ᵐ w ∂ρ,
            (∀ i, P₀ i w = f i w.1 w.2) ∧
            (∀ i, P₁ i w = j i w.1 w.2) ∧
            (∀ k i, PY k i w = d k i w.1 w.2)) ∧
          (∀ (Q₀ Q₁ : Fin 3 → Lp ℝ 2 ρ) (QY : Fin 3 → Fin 3 → Lp ℝ 2 ρ),
            (∀ i, ∀ᵐ w ∂ρ, Q₀ i w = f i w.1 w.2) →
            (∀ i, ∀ᵐ w ∂ρ, Q₁ i w = j i w.1 w.2) →
            (∀ k i, ∀ᵐ w ∂ρ, QY k i w = d k i w.1 w.2) →
            Q₀ = P₀ ∧ Q₁ = P₁ ∧ QY = PY) ∧
          let F₀ := fun w : ℝ × EndBase K side => ∑ i, f i w.1 w.2 ^ 2;
          let F₁ := fun w : ℝ × EndBase K side => ∑ i, j i w.1 w.2 ^ 2;
          let FY := fun w : ℝ × EndBase K side =>
            ∑ ki : Fin 3 × Fin 3, d ki.1 ki.2 w.1 w.2 ^ 2;
          Integrable F₀ ρ ∧ Integrable F₁ ρ ∧ Integrable FY ρ ∧
          (∫ w, F₀ w ∂ρ) = (∑ i, ‖P₀ i‖ ^ 2) ∧
          (∫ w, F₁ w ∂ρ) = (∑ i, ‖P₁ i‖ ^ 2) ∧
          (∫ w, FY w ∂ρ) = (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
          Integrable (fun w => F₁ w + FY w) ρ ∧
          (∫ w, F₁ w + FY w ∂ρ) =
            (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
          ∀ s : Set (ℝ × EndBase K side), MeasurableSet s →
            (∫ w in s, F₀ w ∂ρ) = (∑ i, ∫ w in s, P₀ i w ^ 2 ∂ρ) ∧
            (∫ w in s, F₀ w ∂ρ) ≤ (∑ i, ‖P₀ i‖ ^ 2) ∧
            (∫ w in s, F₁ w ∂ρ) = (∑ i, ∫ w in s, P₁ i w ^ 2 ∂ρ) ∧
            (∫ w in s, FY w ∂ρ) =
              (∑ ki : Fin 3 × Fin 3, ∫ w in s, PY ki.1 ki.2 w ^ 2 ∂ρ) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) =
              (∫ w in s, F₁ w ∂ρ) + (∫ w in s, FY w ∂ρ) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) + (∫ w in sᶜ, F₁ w + FY w ∂ρ) =
              (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) ∧
            (∫ w in s, F₁ w + FY w ∂ρ) ≤
              (∑ i, ‖P₁ i‖ ^ 2) + (∑ ki : Fin 3 × Fin 3, ‖PY ki.1 ki.2‖ ^ 2) := common_signed_end_frames_read_the_entire_scalar_core.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCommonSignedEndFramesReadTheEntireScalarCore
