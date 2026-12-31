import KnotHolonomy.ProofExecution20261113.OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFiniteVolume
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalScalarMixedEndHasItsActualWeakTimeCells

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedScalarGraphHasItsActualEndSquareIntegral

universe u

private abbrev Six := EuclideanSpace ℝ (Fin 6)
private abbrev Three := EuclideanSpace ℝ (Fin 3)

section Restriction

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem square_integral (v : Lp E 2 μ) :
    (∫ q, ‖v q‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq v, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => (real_inner_self_eq_norm_sq (v q)).symm

/-- Restrict the same representative. No distinguished representative
is assumed to be pointwise compatible with subtraction. -/
private def localL2 (D : Set P) (v : Lp E 2 μ) : Lp E 2 (μ.restrict D) :=
  ((Lp.memLp v).restrict D).toLp v

omit [InnerProductSpace ℝ E] in
private theorem localL2_value (D : Set P) (v : Lp E 2 μ) :
    ∀ᵐ q ∂(μ.restrict D), localL2 D v q = v q :=
  ((Lp.memLp v).restrict D).coeFn_toLp

omit [InnerProductSpace ℝ E] in
private theorem localL2_sub (D : Set P) (u v : Lp E 2 μ) :
    localL2 D u - localL2 D v = localL2 D (u-v) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (localL2 D u) (localL2 D v),
    localL2_value D u,localL2_value D v,localL2_value D (u-v),
    ae_restrict_of_ae (Lp.coeFn_sub u v)] with q hd hu hv hs he
  change _ = u q - v q at he
  change _ = localL2 D u q - localL2 D v q at hd
  rw [hd,hu,hv,hs,he]

private theorem localL2_integral (D : Set P) (v : Lp E 2 μ) :
    (∫ q in D, ‖v q‖ ^ 2 ∂μ) = ‖localL2 D v‖ ^ 2 := by
  rw [← square_integral]
  apply integral_congr_ae
  filter_upwards [localL2_value D v] with q hq
  rw [hq]

private theorem localL2_contraction (D : Set P) (v : Lp E 2 μ) :
    ‖localL2 D v‖ ≤ ‖v‖ := by
  have hs : ‖localL2 D v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← localL2_integral,← square_integral v]
    exact setIntegral_le_integral (Lp.memLp v).norm.integrable_sq
      (Eventually.of_forall fun q => sq_nonneg ‖v q‖)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

private theorem localL2_continuous (D : Set P) :
    Continuous (localL2 (μ := μ) (E := E) D) := by
  have hl : LipschitzWith 1 (localL2 (μ := μ) (E := E) D) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm,localL2_sub,NNReal.coe_one,one_mul]
    exact localL2_contraction D (u-v)
  exact hl.continuous

private theorem tendsto_local_square (D : Set P) (v : Lp E 2 μ)
    (vn : ℕ → Lp E 2 μ) (h : Tendsto vn atTop (𝓝 v)) :
    Tendsto (fun n => ∫ q in D, ‖vn n q‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ q in D, ‖v q‖ ^ 2 ∂μ)) := by
  simp only [localL2_integral]
  exact (((localL2_continuous D).tendsto v).comp h).norm.pow 2

omit [InnerProductSpace ℝ E] in
private theorem local_square_zero_iff (D : Set P) (v : Lp E 2 μ) :
    (∫ q in D, ‖v q‖ ^ 2 ∂μ) = 0 ↔ ∀ᵐ q ∂(μ.restrict D), v q = 0 := by
  have hi : Integrable (fun q => ‖v q‖ ^ 2) (μ.restrict D) :=
    ((Lp.memLp v).restrict D).norm.integrable_sq
  have hpos : 0 ≤ᵐ[μ.restrict D] fun q => ‖v q‖ ^ 2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  rw [integral_eq_zero_iff_of_nonneg_ae hpos hi]
  constructor
  · intro h
    filter_upwards [h] with q hq
    change ‖v q‖ ^ 2 = 0 at hq
    simpa using hq
  · intro h
    filter_upwards [h] with q hq
    change ‖v q‖ ^ 2 = 0
    simp [hq]

end Restriction

section Product

variable {T B : Type*} [MeasurableSpace T] [MeasurableSpace B]
  {τ : Measure T} {σ : Measure B}

private theorem sum_three_integral {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Fin 3 → Lp E 2 μ) :
    (∫ q, 2 * ∑ i : Fin 3, ‖u i q‖ ^ 2 ∂μ) =
      2 * ∑ i : Fin 3, ‖u i‖ ^ 2 := by
  rw [integral_const_mul]
  congr 1
  have hi (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :
      Integrable (fun q => ‖u i q‖ ^ 2) μ :=
    (Lp.memLp (u i)).norm.integrable_sq
  rw [integral_finsetSum Finset.univ hi]
  exact Finset.sum_congr rfl fun i _ => square_integral (u i)

private theorem time_slice_integral
    (L : Fin 3 → Lp (Lp ℝ 2 σ) 2 τ) (t : T)
    (d : B → ℝ) (hd : ∀ᵐ p ∂σ, d p = 2 * ∑ i : Fin 3, (L i t p) ^ 2) :
    (∫ p, d p ∂σ) = 2 * ∑ i : Fin 3, ‖L i t‖ ^ 2 := by
  refine Eq.trans ?_ (sum_three_integral (fun i => L i t))
  apply integral_congr_ae
  filter_upwards [hd] with p hp
  simpa only [Real.norm_eq_abs,sq_abs] using hp

/-- Only the density on the product needs joint measurability. The
inner equalities are supplied for almost all times and then almost
all points, which suffices for the two ordinary integral congruences. -/
private theorem product_of_slices [SFinite τ] [SFinite σ]
    (L : Fin 3 → Lp (Lp ℝ 2 σ) 2 τ)
    (d : T × B → ℝ) (hi : Integrable d (τ.prod σ))
    (hd : ∀ᵐ t ∂τ, ∀ᵐ p ∂σ, d (t,p) = 2 * ∑ i : Fin 3, (L i t p) ^ 2) :
    (∫ x, d x ∂(τ.prod σ)) = 2 * ∑ i : Fin 3, ‖L i‖ ^ 2 := by
  rw [integral_prod d hi]
  refine Eq.trans ?_ (sum_three_integral L)
  apply integral_congr_ae
  filter_upwards [hd] with t ht
  exact time_slice_integral L t (fun p => d (t,p)) ht

private theorem transport_square {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (D : Set P) (r : T × B → P) (hr : MeasurePreserving r (τ.prod σ) (μ.restrict D))
    (v : Lp Six 2 μ) :
    Integrable (fun z => ‖v (r z)‖ ^ 2) (τ.prod σ) ∧
    (∫ q in D, ‖v q‖ ^ 2 ∂μ) = ∫ z, ‖v (r z)‖ ^ 2 ∂(τ.prod σ) := by
  let g := fun q => ‖v q‖ ^ 2
  have hg : Integrable g (μ.restrict D) :=
    ((Lp.memLp v).restrict D).norm.integrable_sq
  refine ⟨(hr.integrable_comp hg.aestronglyMeasurable).mpr hg,?_⟩
  have hm : AEStronglyMeasurable g (Measure.map r (τ.prod σ)) := by
    rw [hr.map_eq]
    exact hg.aestronglyMeasurable
  calc
    _ = ∫ q, g q ∂(Measure.map r (τ.prod σ)) := by rw [hr.map_eq]
    _ = _ := integral_map hr.measurable.aemeasurable hm

private theorem common_rows
    (L : Fin 3 → Lp (Lp ℝ 2 σ) 2 τ)
    (a : T × B → Fin 3 → ℝ)
    (h : ∀ i, ∀ᵐ t ∂τ, ∀ᵐ p ∂σ, L i t p = a (t,p) i) :
    ∀ᵐ t ∂τ, ∀ᵐ p ∂σ, ∀ i, L i t p = a (t,p) i := by
  filter_upwards [ae_all_iff.mpr h] with t ht
  exact ae_all_iff.mpr ht

private theorem native_square_of_rows [SFinite τ] [SFinite σ]
    {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (D : Set P) (r : T × B → P) (hr : MeasurePreserving r (τ.prod σ) (μ.restrict D))
    (v : Lp Six 2 μ) (read : P → Six)
    (hv : ∀ᵐ q ∂μ, v q = read q)
    (a : T × B → Fin 3 → ℝ)
    (ha : ∀ z, ‖read (r z)‖ ^ 2 = 2 * ∑ i : Fin 3, (a z i) ^ 2)
    (L : Fin 3 → Lp (Lp ℝ 2 σ) 2 τ)
    (hL : ∀ i, ∀ᵐ t ∂τ, ∀ᵐ p ∂σ, L i t p = a (t,p) i) :
    (∫ q in D, ‖v q‖ ^ 2 ∂μ) = 2 * ∑ i : Fin 3, ‖L i‖ ^ 2 := by
  obtain ⟨hi,he⟩ := transport_square D r hr v
  refine he.trans (product_of_slices L _ hi ?_)
  have hv' : ∀ᵐ z ∂(τ.prod σ), v (r z) = read (r z) :=
    hr.quasiMeasurePreserving.ae (ae_restrict_of_ae hv)
  filter_upwards [Measure.ae_ae_of_ae_prod hv',common_rows L a hL] with t ht hrow
  filter_upwards [ht,hrow] with p hp hcoord
  rw [hp,ha]
  simp only [hcoord]

end Product

section Limits

variable {P T B : Type*} [MeasurableSpace P] [MeasurableSpace T] [MeasurableSpace B]
  {μ : Measure P} {τ : Measure T} {σ : Measure B}

private theorem three_squares_limit
    (L : Fin 3 → Lp (Lp ℝ 2 σ) 2 τ)
    (Ln : ℕ → Fin 3 → Lp (Lp ℝ 2 σ) 2 τ)
    (h : ∀ i, Tendsto (fun n => Ln n i) atTop (𝓝 (L i))) :
    Tendsto (fun n => 2 * ∑ i : Fin 3, ‖Ln n i‖ ^ 2) atTop
      (𝓝 (2 * ∑ i : Fin 3, ‖L i‖ ^ 2)) := by
  have hs : Tendsto (fun n => ∑ i : Fin 3, ‖Ln n i‖ ^ 2) atTop
      (𝓝 (∑ i : Fin 3, ‖L i‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => (h i).norm.pow 2
  exact tendsto_const_nhds.mul hs

private theorem native_square_limit
    (D : Set P)
    (Z : Lp Six 2 μ) (Zn : ℕ → Lp Six 2 μ)
    (hZ : Tendsto Zn atTop (𝓝 Z))
    (L : Fin 3 → Lp (Lp ℝ 2 σ) 2 τ)
    (Ln : ℕ → Fin 3 → Lp (Lp ℝ 2 σ) 2 τ)
    (hL : ∀ i, Tendsto (fun n => Ln n i) atTop (𝓝 (L i)))
    (hn : ∀ n, (∫ q in D, ‖Zn n q‖ ^ 2 ∂μ) = 2 * ∑ i : Fin 3, ‖Ln n i‖ ^ 2) :
    (∫ q in D, ‖Z q‖ ^ 2 ∂μ) = 2 * ∑ i : Fin 3, ‖L i‖ ^ 2 := by
  have hz := tendsto_local_square D Z Zn hZ
  have hl := three_squares_limit L Ln hL
  rw [funext hn] at hz
  exact tendsto_nhds_unique hz hl

private theorem three_squares_zero
    (L : Fin 3 → Lp (Lp ℝ 2 σ) 2 τ) :
    2 * (∑ i : Fin 3, ‖L i‖ ^ 2) = 0 ↔ L = 0 := by
  constructor
  · intro h
    have hsum : ∑ i : Fin 3, ‖L i‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left (by norm_num)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => sq_nonneg ‖L i‖)).mp hsum
    funext i
    simpa using hz i (Finset.mem_univ i)
  · intro h
    rw [h]
    simp

private theorem native_zero_iff
    (D : Set P) (Z : Lp Six 2 μ)
    (L : Fin 3 → Lp (Lp ℝ 2 σ) 2 τ)
    (h : (∫ q in D, ‖Z q‖ ^ 2 ∂μ) = 2 * ∑ i : Fin 3, ‖L i‖ ^ 2) :
    (∀ᵐ q ∂(μ.restrict D), Z q = 0) ↔ L = 0 := by
  rw [← local_square_zero_iff D Z,h]
  exact three_squares_zero L

end Limits

section Old

/-- The uncut physical row in the exact coordinate order used by the
cut. Its energy is controlled using the norm of the original L² input. -/
private def doubled (a : Three) : Six :=
  WithLp.toLp 2 ![a 0,a 1,a 2,a 0,a 1,a 2]

private theorem doubled_norm_sq (a : Three) :
    ‖doubled a‖ ^ 2 = 2 * ‖a‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_six,Fin.sum_univ_three]
  change a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 =
    2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)
  ring

private theorem doubled_continuous : Continuous doubled := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℝ)).comp
    (f := fun a : Three => ![a 0,a 1,a 2,a 0,a 1,a 2])
  apply continuous_pi
  have hc (i : Fin 3) : Continuous (fun a : Three => a i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  intro i
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · exact hc 0
  · exact hc 1
  · exact hc 2

private theorem doubled_memLp {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (A : P → Three) (hA : MemLp A 2 μ) :
    MemLp (fun x => doubled (A x)) 2 μ := by
  have hm := doubled_continuous.comp_aestronglyMeasurable hA.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  exact (hA.norm.integrable_sq.const_mul (2 : ℝ)).congr
    (Eventually.of_forall fun x => (doubled_norm_sq (A x)).symm)

variable {T B : Type*} [MeasurableSpace T] [MeasurableSpace B]
  {τ : Measure T} {σ : Measure B}

private theorem doubled_slice_values
    (L : Fin 3 → Lp (Lp ℝ 2 σ) 2 τ)
    (A : T × B → Three)
    (ha : ∀ᵐ t ∂τ, ∀ᵐ p ∂σ, ∀ i, A (t,p) i = L i t p) :
    ∀ᵐ t ∂τ, ∀ᵐ p ∂σ,
      ‖doubled (A (t,p))‖ ^ 2 = 2 * ∑ i : Fin 3, (L i t p) ^ 2 := by
  filter_upwards [ha] with t ht
  filter_upwards [ht] with p hp
  rw [doubled_norm_sq,EuclideanSpace.real_norm_sq_eq]
  simp only [hp]

private theorem doubled_integral [SFinite τ] [SFinite σ]
    (L : Fin 3 → Lp (Lp ℝ 2 σ) 2 τ)
    (A : T × B → Three) (hA : MemLp A 2 (τ.prod σ))
    (ha : ∀ᵐ t ∂τ, ∀ᵐ p ∂σ, ∀ i, A (t,p) i = L i t p) :
    MemLp (fun x => doubled (A x)) 2 (τ.prod σ) ∧
    (∫ x, ‖doubled (A x)‖ ^ 2 ∂(τ.prod σ)) = 2 * ∑ i : Fin 3, ‖L i‖ ^ 2 := by
  have h := doubled_memLp A hA
  exact ⟨h,product_of_slices L _ h.norm.integrable_sq (doubled_slice_values L A ha)⟩

end Old

/-- Restrict the original graph limit to one physical end and compute
its square integral in the three mixed rows. Every doubled product
representative with the prescribed iterated values has that same
integral, including the uncut representative in the cut identity. -/
theorem the_closed_scalar_graph_has_its_actual_end_square_integral :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → 0 < ν →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : V₂)
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      letI := G.ambientT2
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
      let spaceVol := endBaseVolume K ν side
      let ρ := timeVol.prod spaceVol
      let Slice := Lp (Lp ℝ 2 spaceVol) 2 timeVol
      let z := fun x : ℝ × EndBase K side => c (endTimeCylinder K side x)
      let endRead := fun x => (z x).val
      MeasurePreserving endRead ρ (μ.restrict (nativeEndRegion G side)) →
      ∀ (Z : Lp V₂ 2 μ) (Zn : ℕ → Lp V₂ 2 μ) (β : ℕ → F),
        (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
        (∀ n, ∀ᵐ q ∂μ, Zn n q = readZero (β n) q) →
        Tendsto Zn atTop (𝓝 Z) →
        ∀ (L : Fin 3 → Slice) (Ln : ℕ → Fin 3 → Slice),
          (∀ i, Tendsto (fun n => Ln n i) atTop (𝓝 (L i))) →
          (∀ n i, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂spaceVol,
            Ln n i t p = β n (endRead (t,p))
              ![frame (z (t,p)) 0,frame (z (t,p)) i.succ]) →
          let total := ∫ q in nativeEndRegion G side, ‖Z q‖ ^ 2 ∂μ
          total = 2 * ∑ i : Fin 3, ‖L i‖ ^ 2 ∧
          ((∀ᵐ q ∂(μ.restrict (nativeEndRegion G side)), Z q = 0) ↔ L = 0) ∧
          ∀ A : ℝ × EndBase K side → EuclideanSpace ℝ (Fin 3),
            MemLp A 2 ρ →
            (∀ᵐ t ∂timeVol, ∀ᵐ p ∂spaceVol, ∀ i, A (t,p) i = L i t p) →
            let old := fun x => (WithLp.toLp 2
              ![A x 0,A x 1,A x 2,A x 0,A x 1,A x 2] : V₂)
            MemLp old 2 ρ ∧ (∫ x, ‖old x‖ ^ 2 ∂ρ) = total := by
  classical
  intro K disk ν omega S hG hν side c G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g V₂ F e readZero frame hFrame
  let _ := G.ambientT2
  let _ : MeasurableSpace P := borel P
  intro μ timeVol spaceVol ρ Slice z endRead hPres Z Zn β hSelf hZn hZ L Ln hL hLn total
  have hνReal : 0 < (ν : ℝ) := by exact_mod_cast hν
  let _ : IsFiniteMeasure spaceVol :=
    patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) side) hνReal
  let _ : SFinite timeVol :=
    inferInstanceAs (SFinite ((volume : Measure ℝ).restrict (Ioi (1 : ℝ))))
  let D := nativeEndRegion G side
  let a := fun (n : ℕ) (x : ℝ × EndBase K side) (i : Fin 3) =>
    β n (endRead x) ![frame (z x) 0,frame (z x) i.succ]
  have ha (n : ℕ) (x : ℝ × EndBase K side) :
      ‖readZero (β n) (endRead x)‖ ^ 2 = 2 * ∑ i : Fin 3, (a n x i) ^ 2 := by
    obtain ⟨_,_,_,hread,hmixed⟩ :=
      OriginalSignedEndFrameMeasuresTheActualSixScalarCoordinates.the_signed_end_frame_measures_the_actual_six_scalar_coordinates
        S hG hν side c frame hFrame (β n) (hSelf n) (endTimeCylinder K side x)
    exact hread.trans hmixed
  have hn (n : ℕ) :
      (∫ q in D, ‖Zn n q‖ ^ 2 ∂μ) = 2 * ∑ i : Fin 3, ‖Ln n i‖ ^ 2 :=
    native_square_of_rows (τ := timeVol) (σ := spaceVol)
      D endRead hPres (Zn n) (readZero (β n)) (hZn n) (a n) (ha n) (Ln n) (hLn n)
  have he : total = 2 * ∑ i : Fin 3, ‖L i‖ ^ 2 :=
    native_square_limit D Z Zn hZ L Ln hL hn
  refine ⟨he,native_zero_iff D Z L he,?_⟩
  intro A hA hcoord old
  obtain ⟨hm,hint⟩ := doubled_integral L A hA hcoord
  exact ⟨hm,hint.trans he.symm⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions → 0 < ν →
    ∀ (side : Bool) (c : NativeEndCylinder K side ≃ₜ ↥(nativeEndRegion S.completion side)),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let V₂ := EuclideanSpace ℝ (Fin 6)
    let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ
    let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i
    let readZero := fun (β : F) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
        e q (ASDGeometry.pairSecond i)]) : V₂)
    ∀ (frame : ∀ q : nativeEndRegion G side, Fin 4 → TangentSpace (𝓡 4) q.val),
      SameSignedEndFrame S side c frame →
      letI := G.ambientT2
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      let timeVol := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
      let spaceVol := endBaseVolume K ν side
      let ρ := timeVol.prod spaceVol
      let Slice := Lp (Lp ℝ 2 spaceVol) 2 timeVol
      let z := fun x : ℝ × EndBase K side => c (endTimeCylinder K side x)
      let endRead := fun x => (z x).val
      MeasurePreserving endRead ρ (μ.restrict (nativeEndRegion G side)) →
      ∀ (Z : Lp V₂ 2 μ) (Zn : ℕ → Lp V₂ 2 μ) (β : ℕ → F),
        (∀ n q, ASDGeometry.hodgeAt G g q (β n q) = β n q) →
        (∀ n, ∀ᵐ q ∂μ, Zn n q = readZero (β n) q) →
        Tendsto Zn atTop (𝓝 Z) →
        ∀ (L : Fin 3 → Slice) (Ln : ℕ → Fin 3 → Slice),
          (∀ i, Tendsto (fun n => Ln n i) atTop (𝓝 (L i))) →
          (∀ n i, ∀ᵐ t ∂timeVol, ∀ᵐ p ∂spaceVol,
            Ln n i t p = β n (endRead (t,p))
              ![frame (z (t,p)) 0,frame (z (t,p)) i.succ]) →
          let total := ∫ q in nativeEndRegion G side, ‖Z q‖ ^ 2 ∂μ
          total = 2 * ∑ i : Fin 3, ‖L i‖ ^ 2 ∧
          ((∀ᵐ q ∂(μ.restrict (nativeEndRegion G side)), Z q = 0) ↔ L = 0) ∧
          ∀ A : ℝ × EndBase K side → EuclideanSpace ℝ (Fin 3),
            MemLp A 2 ρ →
            (∀ᵐ t ∂timeVol, ∀ᵐ p ∂spaceVol, ∀ i, A (t,p) i = L i t p) →
            let old := fun x => (WithLp.toLp 2
              ![A x 0,A x 1,A x 2,A x 0,A x 1,A x 2] : V₂)
            MemLp old 2 ρ ∧ (∫ x, ‖old x‖ ^ 2 ∂ρ) = total := the_closed_scalar_graph_has_its_actual_end_square_integral.{u}

end KnotHolonomy.ProofExecution20261113.OriginalClosedScalarGraphHasItsActualEndSquareIntegral
