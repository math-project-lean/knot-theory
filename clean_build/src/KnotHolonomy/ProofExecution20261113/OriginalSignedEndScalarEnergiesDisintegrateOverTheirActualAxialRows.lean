import KnotHolonomy.ProofExecution20261113.OriginalSignedEndMixedRowsMeasureTheScalarGraphEnergies
import KnotHolonomy.ProofExecution20261113.OriginalProductEndJetsSupplyTheAnchoredTraceAndActualCurlRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 20000000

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
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalScalarMixedEndHasItsActualWeakTimeCells
open OriginalTheScalarProductReadGivesEveryOpenTimeSlice
open OriginalTheOpenScalarSlicesHaveOneContinuousClosedPrimitive
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (HalfRows GraphBaseMeasure curlRows divRow)

open OriginalSignedEndMixedRowsMeasureTheScalarGraphEnergies

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndScalarEnergiesDisintegrateOverTheirActualAxialRows

universe u

section ScalarSlices

variable {Q : Type*} [MeasurableSpace Q] {μ : Measure Q}
variable {ι : Type} [Fintype ι]

private theorem square_integrable (X : Lp ℝ 2 μ) :
    Integrable (fun y => (X y) ^ 2) μ :=
  (Lp.memLp X).integrable_sq

private theorem square_integral (X : Lp ℝ 2 μ) :
    (∫ y, (X y) ^ 2 ∂μ) = ‖X‖ ^ 2 := by
  calc
    _ = ∫ y, ⟪X y, X y⟫_ℝ ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change (X y) ^ 2 = ⟪X y, X y⟫_ℝ
        rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    _ = ⟪X, X⟫_ℝ := (L2.inner_def X X).symm
    _ = _ := real_inner_self_eq_norm_sq X

private theorem sum_integrable (X : ι → Lp ℝ 2 μ) :
    Integrable (fun y => ∑ i, (X i y) ^ 2) μ :=
  integrable_finsetSum Finset.univ (f := fun i y => (X i y) ^ 2)
    fun i _ => square_integrable (X i)

private theorem sum_integral (X : ι → Lp ℝ 2 μ) :
    (∫ y, ∑ i, (X i y) ^ 2 ∂μ) = ∑ i, ‖X i‖ ^ 2 := by
  rw [integral_finsetSum Finset.univ (f := fun i y => (X i y) ^ 2)
    (fun i _ => square_integrable (X i))]
  exact Finset.sum_congr rfl fun i _ => square_integral (X i)

private theorem scalar_value_slice
    (X : Fin 3 → Lp ℝ 2 μ) (z : Q → ℝ)
    (hz : ∀ᵐ y ∂μ, z y = 2 * ∑ i, (X i y) ^ 2) :
    (∫ y, z y ∂μ) = 2 * ∑ i, ‖X i‖ ^ 2 := by
  calc
    _ = ∫ y, 2 * ∑ i, (X i y) ^ 2 ∂μ := integral_congr_ae hz
    _ = _ := by rw [integral_const_mul,sum_integral X]

private theorem scalar_derivative_slice
    (J : Fin 3 → Lp ℝ 2 μ) (Y : Fin 3 × Fin 3 → Lp ℝ 2 μ) (a : Q → ℝ)
    (ha : ∀ᵐ y ∂μ, a y =
      4 * ((∑ i, (J i y) ^ 2) + ∑ k : Fin 3, ∑ i : Fin 3, (Y (k,i) y) ^ 2)) :
    (∫ y, a y ∂μ) = 4 * ((∑ i, ‖J i‖ ^ 2) + ∑ ij, ‖Y ij‖ ^ 2) := by
  calc
    _ = ∫ y, 4 * ((∑ i, (J i y) ^ 2) + ∑ ij, (Y ij y) ^ 2) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ha] with y hy
      simp only [Fintype.sum_prod_type]
      exact hy
    _ = _ := by
      rw [integral_const_mul,integral_add (sum_integrable J) (sum_integrable Y),
        sum_integral J,sum_integral Y]

/-- Subtraction in the Hilbert space only agrees with subtraction of
chosen representatives off a null set. Use the three such equalities
before taking the square and the spatial integral. -/
private theorem scalar_residual_slice
    (J R : Fin 3 → Lp ℝ 2 μ) (W : Lp ℝ 2 μ) (b : Q → ℝ)
    (hb : ∀ᵐ y ∂μ, b y = (∑ i, (J i y - R i y) ^ 2) + (W y) ^ 2) :
    (∫ y, b y ∂μ) = (∑ i, ‖J i - R i‖ ^ 2) + ‖W‖ ^ 2 := by
  let X := fun i => J i - R i
  have hX : ∀ i, ∀ᵐ y ∂μ, X i y = J i y - R i y :=
    fun i => Lp.coeFn_sub (J i) (R i)
  calc
    _ = ∫ y, (∑ i, (X i y) ^ 2) + (W y) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hb,ae_all_iff.mpr hX] with y hy hx
      simp only [hx,hy]
    _ = _ := by
      rw [integral_add (sum_integrable X) (square_integrable W),
        sum_integral X,square_integral W]

private theorem read_all_rows (X : ι → AxialSlice μ) (f : ι → ℝ → Q → ℝ)
    (h : ∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, X i t y = f i t y) :
    ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, ∀ i, X i t y = f i t y := by
  filter_upwards [ae_all_iff.mpr h] with t ht
  exact ae_all_iff.mpr ht

private theorem read_derivatives
    (Y : Fin 3 × Fin 3 → AxialSlice μ) (d : Fin 3 → Fin 3 → ℝ → Q → ℝ)
    (h : ∀ k i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, Y (k,i) t y = d k i t y) :
    ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, ∀ k i, Y (k,i) t y = d k i t y := by
  have hp := read_all_rows Y (fun ij => d ij.1 ij.2) (fun ij => h ij.1 ij.2)
  filter_upwards [hp] with t ht
  filter_upwards [ht] with y hy
  exact fun k i => hy (k,i)

/-- Pass from signed scalar frame readings to three spatial integrals
on the same full set of radii. No representative of a time derivative
is specified at a single chosen radius. -/
private theorem common_slices
    (U J R : Fin 3 → AxialSlice μ) (Y : Fin 3 × Fin 3 → AxialSlice μ)
    (W : AxialSlice μ) (z a b : ℝ × Q → ℝ)
    (f j : Fin 3 → ℝ → Q → ℝ) (d : Fin 3 → Fin 3 → ℝ → Q → ℝ)
    (curl : ℝ → Q → Fin 3 → ℝ) (div : ℝ → Q → ℝ)
    (hU : ∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, U i t y = f i t y)
    (hJ : ∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, J i t y = j i t y)
    (hY : ∀ k i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, Y (k,i) t y = d k i t y)
    (hR : ∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, R i t y = curl t y i)
    (hW : ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, W t y = div t y)
    (hpoint : ∀ t y,
      z (t,y) = 2 * ∑ i, (f i t y) ^ 2 ∧
      a (t,y) = 4 * ((∑ i, (j i t y) ^ 2) + ∑ k, ∑ i, (d k i t y) ^ 2) ∧
      b (t,y) = (∑ i, (j i t y - curl t y i) ^ 2) + (div t y) ^ 2) :
    ∀ᵐ t ∂AxialLength,
      (∫ y, z (t,y) ∂μ) = 2 * ∑ i, ‖U i t‖ ^ 2 ∧
      (∫ y, a (t,y) ∂μ) = 4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2) ∧
      (∫ y, b (t,y) ∂μ) = (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 := by
  filter_upwards [read_all_rows U f hU,read_all_rows J j hJ,
    read_derivatives Y d hY,read_all_rows R (fun i t y => curl t y i) hR,hW]
    with t hu hj hd hr hw
  refine ⟨scalar_value_slice (fun i => U i t) (fun y => z (t,y)) ?_,
    scalar_derivative_slice (fun i => J i t) (fun ij => Y ij t) (fun y => a (t,y)) ?_,
    scalar_residual_slice (fun i => J i t) (fun i => R i t) (W t) (fun y => b (t,y)) ?_⟩
  · filter_upwards [hu] with y h
    simp only [h]
    exact (hpoint t y).1
  · filter_upwards [hj,hd] with y h h'
    simp only [h,h']
    exact (hpoint t y).2.1
  · filter_upwards [hj,hr,hw] with y h h' h''
    simp only [h,h',h'']
    exact (hpoint t y).2.2

private theorem integrate_slices [SFinite μ]
    (z : ℝ × Q → ℝ) (Z : ℝ → ℝ)
    (hz : Integrable z (AxialLength.prod μ))
    (hread : ∀ᵐ t ∂AxialLength, (∫ y, z (t,y) ∂μ) = Z t) :
    (∫ w, z w ∂(AxialLength.prod μ)) = ∫ t, Z t ∂AxialLength := by
  rw [integral_prod z hz]
  exact integral_congr_ae hread

/-- A cut in the time variable can be made after choosing representatives.
In particular the null sets in the spatial readings do not depend on
whether the time integral is over a finite strip or an infinite tail. -/
private theorem integrate_cut [SFinite μ]
    (z : ℝ × Q → ℝ) (Z : ℝ → ℝ)
    (hz : Integrable z (AxialLength.prod μ))
    (hread : ∀ᵐ t ∂AxialLength, (∫ y, z (t,y) ∂μ) = Z t)
    (s : Set ℝ) :
    (∫ w, z w ∂((AxialLength.restrict s).prod μ)) =
      ∫ t in s, Z t ∂AxialLength := by
  have hle : (AxialLength.restrict s).prod μ ≤ AxialLength.prod μ :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hi := hz.mono_measure hle
  rw [integral_prod z hi]
  exact integral_congr_ae (ae_restrict_of_ae hread)

private theorem all_cuts [SFinite μ]
    (z a b : ℝ × Q → ℝ)
    (U J R : Fin 3 → AxialSlice μ) (Y : Fin 3 × Fin 3 → AxialSlice μ)
    (W : AxialSlice μ)
    (hz : Integrable z (AxialLength.prod μ))
    (ha : Integrable a (AxialLength.prod μ))
    (hb : Integrable b (AxialLength.prod μ))
    (hz' : ∀ᵐ t ∂AxialLength,
      (∫ y, z (t,y) ∂μ) = 2 * ∑ i, ‖U i t‖ ^ 2)
    (ha' : ∀ᵐ t ∂AxialLength,
      (∫ y, a (t,y) ∂μ) =
        4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2))
    (hb' : ∀ᵐ t ∂AxialLength,
      (∫ y, b (t,y) ∂μ) = (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2)
    (s : Set ℝ) :
    let ms := (AxialLength.restrict s).prod μ
    (∫ w, z w ∂ms) = (∫ t in s, 2 * (∑ i, ‖U i t‖ ^ 2) ∂AxialLength) ∧
    (∫ w, a w ∂ms) =
      (∫ t in s, 4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2) ∂AxialLength) ∧
    (∫ w, b w ∂ms) =
      (∫ t in s, (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength) := by
  intro ms
  have hzCut : (∫ w, z w ∂ms) = ∫ t in s, 2 * (∑ i, ‖U i t‖ ^ 2) ∂AxialLength :=
    integrate_cut z _ hz hz' s
  have haCut : (∫ w, a w ∂ms) =
      ∫ t in s, 4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2) ∂AxialLength :=
    integrate_cut a _ ha ha' s
  have hbCut : (∫ w, b w ∂ms) =
      ∫ t in s, (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength :=
    integrate_cut b _ hb hb' s
  exact ⟨hzCut,haCut,hbCut⟩

end ScalarSlices

theorem signed_end_scalar_energies_disintegrate_over_their_actual_axial_rows :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := CovariantSobolev.metricFrame g
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6))
    let readOne := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      let μ := endBaseVolume K ν side
      let m := AxialLength.prod μ
      let Kb := ASDGeometry.endKnot (K := K) side
      let p := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let q := fun w => (p w).val
      let f := fun (i : Fin 3) t y =>
        β (q (t,y)) ![frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let L := fun w => CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 (q w)
      let j := fun (i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) 0,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let d := fun (k i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) k.succ,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let curl := fun t y =>
        ![d 1 2 t y - d 2 1 t y,d 2 0 t y - d 0 2 t y,d 0 1 t y - d 1 0 t y]
      let div := fun t y => -(∑ i : Fin 3, d i i t y)
      let δstock := fun w (i : Fin 4) =>
        -(∑ k : Fin 4, L w ![e (q w) k,e (q w) k,e (q w) i])
      let z := fun w => ‖readZero β (q w)‖ ^ 2
      let a := fun w => ‖readOne β (q w)‖ ^ 2
      let b := fun w => ∑ i : Fin 4, (δstock w i) ^ 2
      ∀ (U J : Fin 3 → AxialSlice μ) (Y : Fin 3 × Fin 3 → AxialSlice μ),
        let R : Fin 3 → AxialSlice μ := curlRows Kb ν (fun k i => Y (k,i))
        let W := -(∑ i : Fin 3, Y (i,i))
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, U i t y = f i t y) →
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, J i t y = j i t y) →
        (∀ k i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, Y (k,i) t y = d k i t y) →
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, R i t y = curl t y i) →
        (∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, W t y = div t y) →
        Integrable z m → Integrable a m → Integrable b m →
        (∫ w, z w ∂m) = (∫ t, 2 * (∑ i, ‖U i t‖ ^ 2) ∂AxialLength) ∧
        (∫ w, a w ∂m) =
          (∫ t, 4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2) ∂AxialLength) ∧
        (∫ w, b w ∂m) =
          (∫ t, (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength) ∧
        (∀ᵐ t ∂AxialLength,
          (∫ y, z (t,y) ∂μ) = 2 * ∑ i, ‖U i t‖ ^ 2 ∧
          (∫ y, a (t,y) ∂μ) =
            4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2) ∧
          (∫ y, b (t,y) ∂μ) = (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2) ∧
        (∀ s : Set ℝ,
          let ms := (AxialLength.restrict s).prod μ
          (∫ w, z w ∂ms) = (∫ t in s, 2 * (∑ i, ‖U i t‖ ^ 2) ∂AxialLength) ∧
          (∫ w, a w ∂ms) =
            (∫ t in s, 4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2) ∂AxialLength) ∧
          (∫ w, b w ∂ms) =
            (∫ t in s, (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength)) := by
  intro K disk ν omega S hG side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g F e Dref tensor readZero readOne frame hFrame β hSmooth hSelf
    μ m Kb p q f L j d curl div δstock z a b U J Y R W hU hJ hY hR hW hz ha hb
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hG.metric.1
  let _ : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kb hν
  have hpoint : ∀ t y,
      z (t,y) = 2 * ∑ i, (f i t y) ^ 2 ∧
      a (t,y) = 4 * ((∑ i, (j i t y) ^ 2) + ∑ k, ∑ i, (d k i t y) ^ 2) ∧
      b (t,y) = (∑ i, (j i t y - curl t y i) ^ 2) + (div t y) ^ 2 := by
    intro t y
    exact signed_end_mixed_rows_measure_the_scalar_graph_energies
      S hG side c frame hFrame β hSmooth hSelf (endTimeCylinder K side (t,y))
  have hslices := common_slices U J R Y W z a b f j d curl div
    hU hJ hY hR hW hpoint
  have hz' : ∀ᵐ t ∂AxialLength,
      (∫ y, z (t,y) ∂μ) = 2 * ∑ i, ‖U i t‖ ^ 2 :=
    hslices.mono fun _ h => h.1
  have ha' : ∀ᵐ t ∂AxialLength,
      (∫ y, a (t,y) ∂μ) =
        4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2) :=
    hslices.mono fun _ h => h.2.1
  have hb' : ∀ᵐ t ∂AxialLength,
      (∫ y, b (t,y) ∂μ) = (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 :=
    hslices.mono fun _ h => h.2.2
  exact ⟨integrate_slices z _ hz hz',integrate_slices a _ ha ha',
    integrate_slices b _ hb hb',hslices,
    all_cuts z a b U J R Y W hz ha hb hz' ha' hb'⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := CovariantSobolev.metricFrame g
    let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6))
    let readOne := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
        CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
          ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      ∀ β : F, CovariantSobolev.SmoothTensor ℝ (tensor β) →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      let μ := endBaseVolume K ν side
      let m := AxialLength.prod μ
      let Kb := ASDGeometry.endKnot (K := K) side
      let p := fun w : ℝ × EndBase K side => c (endTimeCylinder K side w)
      let q := fun w => (p w).val
      let f := fun (i : Fin 3) t y =>
        β (q (t,y)) ![frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let L := fun w => CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 (q w)
      let j := fun (i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) 0,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let d := fun (k i : Fin 3) t y =>
        L (t,y) ![frame (p (t,y)) k.succ,frame (p (t,y)) 0,frame (p (t,y)) i.succ]
      let curl := fun t y =>
        ![d 1 2 t y - d 2 1 t y,d 2 0 t y - d 0 2 t y,d 0 1 t y - d 1 0 t y]
      let div := fun t y => -(∑ i : Fin 3, d i i t y)
      let δstock := fun w (i : Fin 4) =>
        -(∑ k : Fin 4, L w ![e (q w) k,e (q w) k,e (q w) i])
      let z := fun w => ‖readZero β (q w)‖ ^ 2
      let a := fun w => ‖readOne β (q w)‖ ^ 2
      let b := fun w => ∑ i : Fin 4, (δstock w i) ^ 2
      ∀ (U J : Fin 3 → AxialSlice μ) (Y : Fin 3 × Fin 3 → AxialSlice μ),
        let R : Fin 3 → AxialSlice μ := curlRows Kb ν (fun k i => Y (k,i))
        let W := -(∑ i : Fin 3, Y (i,i))
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, U i t y = f i t y) →
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, J i t y = j i t y) →
        (∀ k i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, Y (k,i) t y = d k i t y) →
        (∀ i, ∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, R i t y = curl t y i) →
        (∀ᵐ t ∂AxialLength, ∀ᵐ y ∂μ, W t y = div t y) →
        Integrable z m → Integrable a m → Integrable b m →
        (∫ w, z w ∂m) = (∫ t, 2 * (∑ i, ‖U i t‖ ^ 2) ∂AxialLength) ∧
        (∫ w, a w ∂m) =
          (∫ t, 4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2) ∂AxialLength) ∧
        (∫ w, b w ∂m) =
          (∫ t, (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength) ∧
        (∀ᵐ t ∂AxialLength,
          (∫ y, z (t,y) ∂μ) = 2 * ∑ i, ‖U i t‖ ^ 2 ∧
          (∫ y, a (t,y) ∂μ) =
            4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2) ∧
          (∫ y, b (t,y) ∂μ) = (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2) ∧
        (∀ s : Set ℝ,
          let ms := (AxialLength.restrict s).prod μ
          (∫ w, z w ∂ms) = (∫ t in s, 2 * (∑ i, ‖U i t‖ ^ 2) ∂AxialLength) ∧
          (∫ w, a w ∂ms) =
            (∫ t in s, 4 * ((∑ i, ‖J i t‖ ^ 2) + ∑ ij, ‖Y ij t‖ ^ 2) ∂AxialLength) ∧
          (∫ w, b w ∂ms) =
            (∫ t in s, (∑ i, ‖J i t - R i t‖ ^ 2) + ‖W t‖ ^ 2 ∂AxialLength)) := signed_end_scalar_energies_disintegrate_over_their_actual_axial_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndScalarEnergiesDisintegrateOverTheirActualAxialRows
