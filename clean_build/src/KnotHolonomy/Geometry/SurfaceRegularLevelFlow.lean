import KnotHolonomy.Geometry.SurfaceMorseCharts
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Actual regular-band flow on compact smooth surfaces

The carrier and native half-plane smooth structure are unchanged. Flows use
only the proved ordinary-model intrinsic interior. Regular-level atlases,
native product diffeomorphisms and boundary collars are separate later steps.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
universe u v
namespace KnotHolonomy.Geometry.SurfaceRegularLevelFlow
open SurfaceLocalGeometry SurfaceRelativeMorse SurfaceMorseCharts
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]

/-- The restriction to the actual intrinsic interior, with its genuine ordinary atlas. -/
def interiorFunction (f : S → ℝ) : SurfaceInterior S → ℝ := fun q => f (q : S)

/-- The actual closed value band in the unchanged interior subtype topology. -/
def interiorBand (f : S → ℝ) (a b : ℝ) : Set (SurfaceInterior S) :=
  interiorFunction f ⁻¹' Icc a b

/-- An actual level subtype, without an assumed one-dimensional smooth atlas. -/
abbrev Level (f : S → ℝ) (a : ℝ) :=
  {q : SurfaceInterior S // interiorFunction f q = a}

/-- The actual band subtype, without an assumed product smooth structure. -/
abbrev ClosedBand (f : S → ℝ) (a b : ℝ) :=
  {q : SurfaceInterior S // interiorFunction f q ∈ Icc a b}

variable [IsManifold boundaryModel ∞ S]

/-- The actual maximal curve; its genuine all-time domain is proved before use. -/
def flow (V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q)
    (z : SurfaceInterior S × ℝ) : SurfaceInterior S :=
  maximalIntegralCurve V z.1 z.2

/-- The restriction is native smooth for the genuine ordinary interior model. -/
theorem interiorFunction_contMDiff (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) :
    ContMDiff ordinaryModel 𝓘(ℝ) ∞ (interiorFunction f) :=
  contMDiff_restrict_interior f.contMDiff


/-- Actual normalized Euclidean vector, transported into the normed tangent. -/
def coordinateRightInverse (G : Plane → ℝ) (v y : Plane) : TangentSpace ordinaryModel y :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm ((fderiv ℝ G y v)⁻¹ • v)

/-- Local native smoothness holds only where the real denominator is nonzero. -/
theorem coordinateRightInverse_contMDiffAt {G : Plane → ℝ}
    (hG : ContDiff ℝ ∞ G) (v y : Plane) (hy : fderiv ℝ G y v ≠ 0) :
    ContMDiffAt ordinaryModel ordinaryModel.tangent ∞
      (fun z => (⟨z,coordinateRightInverse G v z⟩ : TangentBundle ordinaryModel Plane)) y := by
  rw [Bundle.contMDiffAt_section y]
  simp only [trivializationAt_model_space_apply]
  have hD : ContDiffAt ℝ ∞ (fun z => fderiv ℝ G z v) y :=
    (hG.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).contDiffAt.clm_apply contDiffAt_const
  have hW : ContDiffAt ℝ ∞ (fun z => (fderiv ℝ G z v)⁻¹ • v) y :=
    (hD.inv hy).smul contDiffAt_const
  change ContMDiffAt ordinaryModel ordinaryModel ∞
    (fun z => (fderiv ℝ G z v)⁻¹ • v) y
  exact hW.contMDiffAt

/-- The actual fixed ordinary chart has a genuinely invertible differential on
its real source. No inverse is used at a junk chart point. -/
theorem interiorChart_mfderiv_isInvertible (c q : SurfaceInterior S)
    (hq : q ∈ (interiorChart c).source) :
    (mfderiv ordinaryModel ordinaryModel (interiorChart c) q).IsInvertible := by
  let _ : IsManifold ordinaryModel 1 (SurfaceInterior S) :=
    IsManifold.of_le (n := ∞) (by norm_num)
  have hi := isInvertible_mfderiv_extChartAt (I := ordinaryModel) (x := c) (y := q)
    (by simpa only [extChartAt_source, interior_chartAt] using hq)
  simpa only [ordinaryModel, extChartAt, interior_chartAt, mfld_simps] using hi

/-- The actual pullback of the normalized Euclidean field in one fixed chart. -/
def localChartRightInverse (G : Plane → ℝ) (v : Plane) (c : SurfaceInterior S)
    (q : SurfaceInterior S) : TangentSpace ordinaryModel q :=
  VectorField.mpullback ordinaryModel ordinaryModel (interiorChart c)
    (coordinateRightInverse G v) q

/-- Genuine local tangent-section smoothness of the actual chart pullback. -/
theorem localChartRightInverse_contMDiffAt {G : Plane → ℝ}
    (hG : ContDiff ℝ ∞ G) (v : Plane) (c q : SurfaceInterior S)
    (hq : q ∈ (interiorChart c).source)
    (hy : fderiv ℝ G (interiorChart c q) v ≠ 0) :
    ContMDiffAt ordinaryModel ordinaryModel.tangent ∞
      (fun z => (⟨z,localChartRightInverse G v c z⟩ :
        TangentBundle ordinaryModel (SurfaceInterior S))) q := by
  let _ : IsManifold ordinaryModel 1 (SurfaceInterior S) :=
    IsManifold.of_le (n := ∞) (by norm_num)
  have he : ContMDiffAt ordinaryModel ordinaryModel ∞ (interiorChart c) q :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := ordinaryModel) (n := ∞) c) hq
  exact (coordinateRightInverse_contMDiffAt hG v (interiorChart c q) hy).mpullback_vectorField_preimage he (interiorChart_mfderiv_isInvertible c q hq)
      (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)

/-- A true same-germ chart representation gives the genuine normalized native
scalar differential, with actual derivative-inverse and normed tangent casts. -/
theorem localChartRightInverse_normalized
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {G : Plane → ℝ}
    (hG : ContDiff ℝ ∞ G) (v : Plane) (c q : SurfaceInterior S)
    (hq : q ∈ (interiorChart c).source)
    (hEq : (G ∘ interiorChart c) =ᶠ[𝓝 q] interiorFunction f)
    (hy : fderiv ℝ G (interiorChart c q) v ≠ 0) :
    mvfderiv ordinaryModel (interiorFunction f) q (localChartRightInverse G v c q) = 1 := by
  have he : ContMDiffAt ordinaryModel ordinaryModel ∞ (interiorChart c) q :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := ordinaryModel) (n := ∞) c) hq
  have hD : mvfderiv ordinaryModel (G ∘ interiorChart c) q =
      mvfderiv ordinaryModel (interiorFunction f) q := by
    unfold mvfderiv
    rw [hEq.mfderiv_eq]
    ext w
    rfl
  rw [← hD, mvfderiv_comp q
    (hG.contDiffAt.contMDiffAt.mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0))
    (he.mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)), ContinuousLinearMap.comp_apply]
  change mvfderiv ordinaryModel G (interiorChart c q)
    ((mfderiv ordinaryModel ordinaryModel (interiorChart c) q)
      ((mfderiv ordinaryModel ordinaryModel (interiorChart c) q).inverse
        (coordinateRightInverse G v (interiorChart c q)))) = 1
  rw [(interiorChart_mfderiv_isInvertible c q hq).self_apply_inverse]
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, coordinateRightInverse,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, map_smul, smul_eq_mul]
  exact inv_mul_cancel₀ hy

/-- At an actual original noncritical interior point a fixed real chart,
a true same-germ global scalar adapter, and an actual denominator give a
native smooth normalized local tangent section. -/
theorem exists_local_normalized_field
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (p : SurfaceInterior S)
    (hp : ¬IsCritical f (p : S)) :
    ∃ (U : Set (SurfaceInterior S))
      (V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q),
      IsOpen U ∧ p ∈ U ∧
      ContMDiffOn ordinaryModel ordinaryModel.tangent ∞
        (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (SurfaceInterior S))) U ∧
      (∀ q ∈ U, mvfderiv ordinaryModel (interiorFunction f) q (V q) = 1) := by
  classical
  let e := interiorChart p
  let g := coordinateFunction f p
  have hpE : p ∈ e.source := mem_chart_source Plane p
  have hxE : e p ∈ e.target := e.map_source hpE
  have hg : ContDiffOn ℝ ∞ g e.target := fun y hy =>
    (coordinateFunction_contDiffAt f.contMDiff p hy).contDiffWithinAt
  obtain ⟨G,hG,hEq⟩ := exists_global_smooth_germ_on_open e.open_target hg hxE
  have hgR : fderiv ℝ g (e p) ≠ 0 := by
    intro hz
    exact hp ((preferred_coordinateCritical_iff f.contMDiff p).mp hz)
  have hGR : fderiv ℝ G (e p) ≠ 0 := by
    rw [hEq.fderiv_eq]
    exact hgR
  obtain ⟨v,hv⟩ : ∃ v : Plane, fderiv ℝ G (e p) v ≠ 0 := by
    by_contra h
    push Not at h
    apply hGR
    ext v
    exact h v
  obtain ⟨W,hWG,hWopen,hxW⟩ := mem_nhds_iff.mp hEq
  let D : Set Plane := {y | fderiv ℝ G y v ≠ 0}
  have hDv : ContDiff ℝ ∞ (fun y => fderiv ℝ G y v) :=
    (hG.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
  have hDopen : IsOpen D := isOpen_ne_fun hDv.continuous continuous_const
  let U : Set (SurfaceInterior S) := e.source ∩ e ⁻¹' (W ∩ D)
  have hUopen : IsOpen U := e.isOpen_inter_preimage (hWopen.inter hDopen)
  have hpU : p ∈ U := ⟨hpE,hxW,hv⟩
  refine ⟨U,localChartRightInverse G v p,hUopen,hpU,?_,?_⟩
  · intro q hq
    exact (localChartRightInverse_contMDiffAt hG v p q hq.1 hq.2.2).contMDiffWithinAt
  · intro q hq
    have hNativeGerm : (G ∘ interiorChart p) =ᶠ[𝓝 q] interiorFunction f := by
      filter_upwards [hUopen.mem_nhds hq] with r hr
      change G (e r) = f (r : S)
      rw [hWG hr.2.1]
      change f ((e.symm (e r) : SurfaceInterior S) : S) = f (r : S)
      rw [e.left_inv hr.1]
    exact localChartRightInverse_normalized f hG v p q hq.1 hNativeGerm hq.2.2
variable [T2Space S] [CompactSpace S]


/-- Actual finite original-surface bump support and native tangent-section gluing
construct a smooth compactly supported df right inverse on an open neighborhood
of every given actual compact interior regular set. -/
theorem exists_compactly_supported_normalized_field
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (K₀ : Set S) (hK₀ : IsCompact K₀)
    (hK₀I : K₀ ⊆ boundaryModel.interior S)
    (hK₀R : ∀ p ∈ K₀, ¬IsCritical f p) :
    ∃ (N K : Set (SurfaceInterior S))
      (V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q),
      IsOpen N ∧ (Subtype.val ⁻¹' K₀) ⊆ N ∧ IsCompact K ∧
      (∀ q ∉ K, V q = 0) ∧
      ContMDiff ordinaryModel ordinaryModel.tangent ∞
        (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (SurfaceInterior S))) ∧
      (∀ q ∈ N, mvfderiv ordinaryModel (interiorFunction f) q (V q) = 1) := by
  classical
  choose U L hU hpU hL hLN using
    (fun p : K₀ => exists_local_normalized_field f ⟨p.1,hK₀I p.2⟩ (hK₀R p.1 p.2))
  let Uold : S → Set S := fun p =>
    if hp : p ∈ K₀ then (Subtype.val : SurfaceInterior S → S) '' U ⟨p,hp⟩ else univ
  have hUold : ∀ p ∈ K₀, Uold p ∈ 𝓝 p := by
    intro p hp
    dsimp only [Uold]
    rw [dite_eq_left hp]
    apply ((interior_inclusion_isOpenEmbedding (S := S)).isOpenMap _ (hU ⟨p,hp⟩)).mem_nhds
    exact ⟨⟨p,hK₀I hp⟩,hpU ⟨p,hp⟩,rfl⟩
  obtain ⟨κ,b,hb⟩ := SmoothBumpCovering.exists_isSubordinate boundaryModel hK₀.isClosed
    (U := Uold) hUold
  let _ : Fintype κ := b.fintype
  let c : κ → K₀ := fun i => ⟨b.c i,b.c_mem' i⟩
  let w := b.toSmoothPartitionOfUnity
  have hbU : ∀ i, tsupport (b i) ⊆ (Subtype.val : SurfaceInterior S → S) '' U (c i) := by
    intro i
    simpa only [Uold,dite_eq_left (b.c_mem' i),c] using hb i
  have hwU : ∀ i, tsupport (w i) ⊆ (Subtype.val : SurfaceInterior S → S) '' U (c i) := by
    intro i
    simpa only [w,Uold,dite_eq_left (b.c_mem' i),c] using hb.toSmoothPartitionOfUnity i
  let ψ : κ → SurfaceInterior S → ℝ := fun i q => w i (q : S)
  have hψ : ∀ i, ContMDiff ordinaryModel 𝓘(ℝ) ∞ (ψ i) := fun i =>
    contMDiff_restrict_interior (w i).contMDiff
  have hψSupp : ∀ i, tsupport (ψ i) ⊆ U (c i) := by
    intro i
    have hSupp : support (ψ i) ⊆ (Subtype.val : SurfaceInterior S → S) ⁻¹' tsupport (w i) := by
      intro q hq
      exact subset_closure (show (q : S) ∈ support (w i) from hq)
    have hTsupp : tsupport (ψ i) ⊆
        (Subtype.val : SurfaceInterior S → S) ⁻¹' tsupport (w i) :=
      closure_minimal hSupp ((isClosed_tsupport (w i)).preimage continuous_subtype_val)
    intro q hq
    obtain ⟨r,hr,hrq⟩ := hwU i (hTsupp hq)
    have heq : r = q := Subtype.ext hrq
    simpa only [heq] using hr
  let V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q :=
    fun q => ∑ i : κ, ψ i q • L (c i) q
  have hWeighted : ∀ i, ContMDiff ordinaryModel ordinaryModel.tangent ∞
      (fun q => (⟨q,ψ i q • L (c i) q⟩ : TangentBundle ordinaryModel (SurfaceInterior S))) := by
    intro i
    exact ContMDiffOn.smul_section_of_tsupport (hψ i).contMDiffOn (hU (c i))
      (hψSupp i) (hL (c i))
  have hV : ContMDiff ordinaryModel ordinaryModel.tangent ∞
      (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (SurfaceInterior S))) := by
    simpa only [V] using ContMDiff.sum_section (s := Finset.univ)
      (fun i _ => hWeighted i)
  let Kold : Set S := ⋃ i : κ, tsupport (b i)
  have hKold : IsCompact Kold := isCompact_iUnion (fun i => (isClosed_tsupport (b i)).isCompact)
  have hKoldRange : Kold ⊆ range (Subtype.val : SurfaceInterior S → S) := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨q,_,hqp⟩ := hbU i hi
    exact ⟨q,hqp⟩
  let K : Set (SurfaceInterior S) := Subtype.val ⁻¹' Kold
  have hK : IsCompact K := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    hKold hKoldRange
  have hZero : ∀ q ∉ K, V q = 0 := by
    intro q hq
    apply Finset.sum_eq_zero
    intro i _
    have hqb : (q : S) ∉ tsupport (b i) := fun h => hq (mem_iUnion.mpr ⟨i,h⟩)
    have hb0 : b i (q : S) = 0 := image_eq_zero_of_notMem_tsupport hqb
    have hw0 : w i (q : S) = 0 := b.toSmoothPartitionOfUnity_zero_of_zero hb0
    simp only [ψ,hw0,zero_smul]
  let Nold : Set S := ⋃ i : κ, interior {p : S | b i p = 1}
  let N : Set (SurfaceInterior S) := Subtype.val ⁻¹' Nold
  have hN : IsOpen N := (isOpen_iUnion (fun _ => isOpen_interior)).preimage continuous_subtype_val
  have hK₀N : (Subtype.val : SurfaceInterior S → S) ⁻¹' K₀ ⊆ N := by
    intro q hq
    exact mem_iUnion.mpr ⟨b.ind (q : S) hq,
      mem_interior_iff_mem_nhds.mpr (b.eventuallyEq_one (q : S) hq)⟩
  have hSum : ∀ q ∈ N, ∑ i : κ, ψ i q = 1 := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    have hbi : b i (q : S) = 1 := interior_subset (s := {p : S | b i p = 1}) hi
    have hprod : ∏ᶠ j : κ, (1 - b j (q : S)) = 0 :=
      finprod_eq_zero (fun j : κ => 1 - b j (q : S)) i (by rw [hbi]; exact sub_self 1)
        (Set.toFinite _)
    have hsum := b.sum_toSmoothPartitionOfUnity_eq (q : S)
    rw [finsum_eq_sum_of_fintype,hprod,sub_zero] at hsum
    exact hsum
  have hNormalize : ∀ q ∈ N, mvfderiv ordinaryModel (interiorFunction f) q (V q) = 1 := by
    intro q hq
    change mvfderiv ordinaryModel (interiorFunction f) q (∑ i : κ, ψ i q • L (c i) q) = 1
    rw [map_sum]
    calc
      ∑ i : κ, mvfderiv ordinaryModel (interiorFunction f) q (ψ i q • L (c i) q) =
          ∑ i : κ, ψ i q := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hψ0 : ψ i q = 0
        · simp only [hψ0,zero_smul,map_zero]
        · have hqt : q ∈ tsupport (ψ i) := subset_closure hψ0
          rw [map_smul,hLN (c i) q (hψSupp i hqt),smul_eq_mul,mul_one]
      _ = 1 := hSum q hq
  exact ⟨N,K,V,hN,hK₀N,hK,hZero,hV,hNormalize⟩
omit [T2Space S] in
/-- A genuine expanded regular buffer comes from closed actual critical image
and compactness. Its compactness in the noncompact interior is proved through
the actual subtype embedding, not by declaring the whole interior compact. -/
theorem exists_regular_buffer
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    ∃ δ : ℝ, 0 < δ ∧ b + δ < 1 ∧
      (f ⁻¹' Icc (a - δ) (b + δ) ⊆ boundaryModel.interior S) ∧
      IsCompact (interiorBand f (a - δ) (b + δ)) ∧
      (∀ p : S, f p ∈ Icc (a - δ) (b + δ) → ¬IsCritical f p) := by
  let C : Set ℝ := f '' criticalLocus f
  have hC : IsCompact C :=
    (criticalLocus_isClosed f.contMDiff).isCompact.image f.contMDiff.continuous
  have hValue : ∀ x ∈ Icc a b, x ∉ C := by
    intro x hx
    rintro ⟨p, hp, hpx⟩
    exact hRegular p (by simpa only [hpx] using hx) hp
  obtain ⟨ra, hra, hba⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl a
    (hValue a ⟨le_rfl, hab.le⟩)
  obtain ⟨rb, hrb, hbb⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl b
    (hValue b ⟨hab.le, le_rfl⟩)
  let r := min ra (min rb (1 - b))
  let δ := r / 2
  have hr : 0 < r := lt_min hra (lt_min hrb (by linarith))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hra' : r ≤ ra := min_le_left _ _
  have hrb' : r ≤ rb := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 - b := (min_le_right _ _).trans (min_le_right _ _)
  have hδa : δ < ra := by dsimp [δ]; linarith
  have hδb : δ < rb := by dsimp [δ]; linarith
  have hδ1 : b + δ < 1 := by dsimp [δ]; linarith
  have hValue' : ∀ x ∈ Icc (a - δ) (b + δ), x ∉ C := by
    intro x hx
    by_cases hxa : x < a
    · apply hba
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxa)]
      linarith [hx.1]
    · by_cases hxb : b < x
      · apply hbb
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxb)]
        linarith [hx.2]
      · exact hValue x ⟨le_of_not_gt hxa, le_of_not_gt hxb⟩
  have hInside : f ⁻¹' Icc (a - δ) (b + δ) ⊆ boundaryModel.interior S := by
    intro p hp
    apply (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
    intro hpB
    have hfp := hBoundary p hpB
    have hle : f p ≤ b + δ := hp.2
    linarith
  have hBand : IsCompact (f ⁻¹' Icc (a - δ) (b + δ)) :=
    (isClosed_Icc.preimage f.contMDiff.continuous).isCompact
  have hRange : f ⁻¹' Icc (a - δ) (b + δ) ⊆
      range (Subtype.val : SurfaceInterior S → S) := by
    intro p hp
    exact ⟨⟨p, hInside hp⟩, rfl⟩
  have hInteriorCompact : IsCompact (interiorBand f (a - δ) (b + δ)) := by
    change IsCompact ((Subtype.val : SurfaceInterior S → S) ⁻¹'
      (f ⁻¹' Icc (a - δ) (b + δ)))
    exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hBand hRange
  refine ⟨δ, hδ, hδ1, hInside, hInteriorCompact, ?_⟩
  intro p hp hCrit
  exact hValue' (f p) hp ⟨p, hCrit, rfl⟩


omit [T2Space S] [CompactSpace S] in
private theorem stationary_integralCurve
    (V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q)
    (y : SurfaceInterior S) (hy : V y = 0) :
    IsMIntegralCurve (fun _ : ℝ => y) V := by
  intro t
  convert hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := ordinaryModel) y t using 1
  simp [hy]

omit [CompactSpace S] in
/-- Actual compact support yields confinement of every maximal curve before
all-time existence is concluded. Restarting uses only already valid times. -/
theorem compact_support_flow
    (V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q)
    (hV : ContMDiff ordinaryModel ordinaryModel.tangent ∞
      (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (SurfaceInterior S))))
    (K : Set (SurfaceInterior S)) (hK : IsCompact K)
    (hZero : ∀ q ∉ K, V q = 0) :
    (∀ q : SurfaceInterior S, maximalIntegralCurveInterval V q = univ) ∧
    (∀ q : SurfaceInterior S, IsMIntegralCurve (fun t => flow V (q,t)) V) ∧
    ContMDiff (ordinaryModel.prod 𝓘(ℝ)) ordinaryModel ∞ (flow V) ∧
    (∀ q : SurfaceInterior S, flow V (q,0) = q) ∧
    (∀ q : SurfaceInterior S, ∀ t s : ℝ,
      flow V (q,t+s) = flow V (flow V (q,t),s)) := by
  let _ : IsManifold ordinaryModel 1 (SurfaceInterior S) :=
    IsManifold.of_le (n := ∞) (by norm_num)
  have hV1 : ContMDiff ordinaryModel ordinaryModel.tangent 1
      (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (SurfaceInterior S))) :=
    hV.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hStationary : ∀ y : SurfaceInterior S, V y = 0 →
      ∀ t : ℝ, maximalIntegralCurve V y t = y := by
    intro y hy
    have hc := stationary_integralCurve V y hy
    have hDy : maximalIntegralCurveInterval V y = univ :=
      (maximalIntegralCurveInterval_eq_univ_iff hV1).mpr ⟨fun _ => y, rfl, hc⟩
    have hMy : IsMIntegralCurve (maximalIntegralCurve V y) V := by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← hDy]
      exact isMIntegralCurveOn_maximalIntegralCurve hV1
    have heq : maximalIntegralCurve V y = (fun _ : ℝ => y) :=
      isMIntegralCurve_eq_of_contMDiff (fun _ => BoundarylessManifold.isInteriorPoint)
        hV1 hMy hc (t₀ := 0)
        (maximalIntegralCurve_zero (hDy ▸ mem_univ 0))
    intro t
    exact congrFun heq t
  have hComplete : ∀ q : SurfaceInterior S, maximalIntegralCurveInterval V q = univ := by
    intro q
    have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval V q :=
      zero_mem_maximalIntegralCurveInterval hV1.contMDiffAt
    apply maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo hV1 h0
      (hK.union isCompact_singleton)
    intro t ht
    by_cases hyK : maximalIntegralCurve V q t ∈ K
    · exact Or.inl hyK
    · let y := maximalIntegralCurve V q t
      have hy : V y = 0 := hZero y hyK
      have hRestart : maximalIntegralCurve V q (t + (-t)) =
          maximalIntegralCurve V y (-t) :=
        TauCeti.maximalIntegralCurve_add hV1 ht (by simpa only [add_neg_cancel] using h0)
      have hBack : q = maximalIntegralCurve V y (-t) := by
        simpa only [add_neg_cancel, maximalIntegralCurve_zero h0] using hRestart
      exact Or.inr (mem_singleton_iff.mpr ((hBack.trans (hStationary y hy (-t))).symm))
  have hIntegral : ∀ q : SurfaceInterior S, IsMIntegralCurve (fun t => flow V (q,t)) V := by
    intro q
    change IsMIntegralCurve (maximalIntegralCurve V q) V
    rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← hComplete q]
    exact isMIntegralCurveOn_maximalIntegralCurve hV1
  have hDomain : TauCeti.maximalIntegralCurveFlowDomain V = univ := by
    ext z
    change (z.2 ∈ maximalIntegralCurveInterval V z.1) ↔ True
    simp only [hComplete z.1, mem_univ]
  have hSmooth : ContMDiff (ordinaryModel.prod 𝓘(ℝ)) ordinaryModel ∞ (flow V) := by
    unfold flow
    rw [← contMDiffOn_univ, ← hDomain]
    exact TauCeti.contMDiffOn_maximalIntegralCurve (v := V) (n := (⊤ : ℕ∞))
      (by simp : (1 : ℕ∞) ≤ (⊤ : ℕ∞)) hV
  refine ⟨hComplete, hIntegral, hSmooth, ?_, ?_⟩
  · intro q
    exact maximalIntegralCurve_zero (hComplete q ▸ mem_univ 0)
  · intro q t s
    exact TauCeti.maximalIntegralCurve_add hV1
      (hComplete q ▸ mem_univ t) (hComplete q ▸ mem_univ (t+s))

/-- The scalar-strip first-exit argument, with both signed closed time segments.
The component is taken in the actual scalar preimage of the buffer, rather
than in an arbitrary vector-field normalization neighborhood. -/
private theorem scalar_strip_transport {F : ℝ → ℝ} (hF : Continuous F)
    {a b δ : ℝ} (hδ : 0 < δ) (h0 : F 0 ∈ Icc a b)
    (hDeriv : ∀ s : ℝ, F s ∈ Ioo (a-δ) (b+δ) → HasDerivAt F 1 s)
    {t : ℝ} (ht : F 0+t ∈ Icc a b) : F t = F 0+t := by
  let P : Set ℝ := F ⁻¹' Ioo (a-δ) (b+δ)
  let Q : Set ℝ := connectedComponentIn P 0
  let ℓ : ℝ → ℝ := fun s => F 0+s
  have hPOpen : IsOpen P := isOpen_Ioo.preimage hF
  have h0P : (0 : ℝ) ∈ P := by
    constructor <;> linarith [h0.1,h0.2]
  have h0Q : (0 : ℝ) ∈ Q := mem_connectedComponentIn h0P
  have hQOpen : IsOpen Q := hPOpen.connectedComponentIn
  have hQPre : IsPreconnected Q := isPreconnected_connectedComponentIn
  have hQP : Q ⊆ P := connectedComponentIn_subset P 0
  have hℓ : ∀ s : ℝ, HasDerivAt ℓ 1 s := by
    intro s
    convert! (hasDerivAt_id s).const_add (F 0) using 1
  have hEq : EqOn F ℓ Q := hQOpen.eqOn_of_deriv_eq hQPre
    (fun s hs => (hDeriv s (hQP hs)).differentiableAt.differentiableWithinAt)
    (fun s _ => (hℓ s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hDeriv s (hQP hs)).deriv,(hℓ s).deriv]) h0Q (by simp [ℓ])
  have hEqClosure : closure Q ⊆ {s : ℝ | F s = ℓ s} :=
    closure_minimal hEq (isClosed_eq hF (continuous_const.add continuous_id))
  let D : Set ℝ := Icc (min 0 t) (max 0 t)
  have h0D : (0 : ℝ) ∈ D := ⟨min_le_left _ _,le_max_left _ _⟩
  have htD : t ∈ D := ⟨min_le_right _ _,le_max_right _ _⟩
  have hLine : ∀ s ∈ D, ℓ s ∈ Ioo (a-δ) (b+δ) := by
    intro s hs
    rcases le_total 0 t with hpos | hneg
    · have hD : D = Icc 0 t := by dsimp [D]; rw [min_eq_left hpos,max_eq_right hpos]
      rw [hD] at hs
      dsimp only [ℓ]
      constructor <;> linarith [h0.1,h0.2,ht.1,ht.2,hs.1,hs.2]
    · have hD : D = Icc t 0 := by dsimp [D]; rw [min_eq_right hneg,max_eq_left hneg]
      rw [hD] at hs
      dsimp only [ℓ]
      constructor <;> linarith [h0.1,h0.2,ht.1,ht.2,hs.1,hs.2]
  have hBoundaryClosure : closure Q ∩ D ⊆ Q := by
    intro s hs
    have hsP : s ∈ P := by
      change F s ∈ Ioo (a-δ) (b+δ)
      rw [hEqClosure hs.1]
      exact hLine s hs.2
    have hInsertClosure : insert s Q ⊆ closure Q := by
      intro r hr
      rcases mem_insert_iff.mp hr with hr | hr
      · simpa only [hr] using hs.1
      · exact subset_closure hr
    have hInsertPre : IsPreconnected (insert s Q) :=
      hQPre.subset_closure (subset_insert s Q) hInsertClosure
    have hInsertP : insert s Q ⊆ P := by
      intro r hr
      rcases mem_insert_iff.mp hr with hr | hr
      · simpa only [hr] using hsP
      · exact hQP hr
    exact hInsertPre.subset_connectedComponentIn (mem_insert_of_mem s h0Q)
      hInsertP (mem_insert s Q)
  have hDQ : D ⊆ Q := isPreconnected_Icc.subset_of_closure_inter_subset hQOpen
    ⟨0,h0D,h0Q⟩ hBoundaryClosure
  exact hEq (hDQ htD)

omit [T2Space S] [CompactSpace S] in
/-- The genuine native scalar chain rule along an actual integral curve,
including the canonical real tangent conversion. -/
private theorem integralCurve_value_hasDerivAt
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q)
    (γ : ℝ → SurfaceInterior S) (hγ : IsMIntegralCurve γ V) (t : ℝ) :
    HasDerivAt (fun s => interiorFunction f (γ s))
      (mvfderiv ordinaryModel (interiorFunction f) (γ t) (V (γ t))) t := by
  have hd := ((interiorFunction_contMDiff f).contMDiffAt (x := γ t)).mdifferentiableAt
    (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hc := (hd.hasMFDerivAt.comp t (hγ t)).hasFDerivAt.hasDerivAt
  convert! hc using 1
  change (mfderiv ordinaryModel 𝓘(ℝ) (interiorFunction f) (γ t)) (V (γ t)) =
    (mfderiv ordinaryModel 𝓘(ℝ) (interiorFunction f) (γ t)) ((1 : ℝ) • V (γ t))
  rw [one_smul]

omit [T2Space S] [CompactSpace S] in
/-- Actual scalar-strip transport along the actual complete curve includes
both signed closed time segments and their endpoints. -/
theorem flow_value_linear
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q)
    (hIntegral : ∀ q : SurfaceInterior S, IsMIntegralCurve (fun t => flow V (q,t)) V)
    (hZero : ∀ q : SurfaceInterior S, flow V (q,0) = q)
    {a b δ : ℝ} (hδ : 0 < δ) (N : Set (SurfaceInterior S))
    (hBandN : interiorBand f (a-δ) (b+δ) ⊆ N)
    (hNormalize : ∀ q ∈ N, mvfderiv ordinaryModel (interiorFunction f) q (V q) = 1)
    (q : SurfaceInterior S) (hq : interiorFunction f q ∈ Icc a b)
    (t : ℝ) (ht : interiorFunction f q+t ∈ Icc a b) :
    interiorFunction f (flow V (q,t)) = interiorFunction f q+t := by
  let F : ℝ → ℝ := fun s => interiorFunction f (flow V (q,s))
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun s =>
    (integralCurve_value_hasDerivAt f V (fun r => flow V (q,r)) (hIntegral q) s).continuousAt)
  have hF0 : F 0 = interiorFunction f q := by dsimp only [F]; rw [hZero q]
  have hDeriv : ∀ s : ℝ, F s ∈ Ioo (a-δ) (b+δ) → HasDerivAt F 1 s := by
    intro s hs
    have hNs : flow V (q,s) ∈ N := hBandN ⟨hs.1.le,hs.2.le⟩
    have hd := integralCurve_value_hasDerivAt f V (fun r => flow V (q,r)) (hIntegral q) s
    rw [hNormalize (flow V (q,s)) hNs] at hd
    exact hd
  have hInit : F 0 ∈ Icc a b := by rw [hF0]; exact hq
  have hEnd : F 0+t ∈ Icc a b := by rw [hF0]; exact ht
  have hTransport := scalar_strip_transport hF hδ hInit hDeriv hEnd
  simpa only [F,hF0] using hTransport

omit [T2Space S] [CompactSpace S] in
/-- Actual forward and backward transport construct a surjective homeomorphism
of the whole closed band, including both levels and the empty-level case. -/
theorem closed_band_homeomorph
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q)
    (hSmooth : ContMDiff (ordinaryModel.prod 𝓘(ℝ)) ordinaryModel ∞ (flow V))
    (hZero : ∀ q : SurfaceInterior S, flow V (q,0) = q)
    (hAdd : ∀ q : SurfaceInterior S, ∀ t s : ℝ,
      flow V (q,t+s) = flow V (flow V (q,t),s))
    {a b : ℝ} (hab : a < b)
    (hLinear : ∀ q : SurfaceInterior S, interiorFunction f q ∈ Icc a b →
      ∀ t : ℝ, interiorFunction f q+t ∈ Icc a b →
        interiorFunction f (flow V (q,t)) = interiorFunction f q+t) :
    ∃ e : (Level f a × ↥(Icc a b)) ≃ₜ ClosedBand f a b,
      (∀ z : Level f a × ↥(Icc a b),
        (e z).1 = flow V (z.1.1,z.2.val-a)) ∧
      (∀ q : ClosedBand f a b,
        (e.symm q).1.1 = flow V (q.1,a-interiorFunction f q.1)) ∧
      (∀ q : ClosedBand f a b, (e.symm q).2.val = interiorFunction f q.1) := by
  have hForwardValue : ∀ z : Level f a × ↥(Icc a b),
      interiorFunction f (flow V (z.1.1,z.2.val-a)) = z.2.val := by
    intro z
    have hStart : interiorFunction f z.1.1 ∈ Icc a b := by
      rw [z.1.2]; exact ⟨le_rfl,hab.le⟩
    have hTime : interiorFunction f z.1.1+(z.2.val-a) = z.2.val := by rw [z.1.2]; ring
    have hEnd : interiorFunction f z.1.1+(z.2.val-a) ∈ Icc a b := by
      rw [hTime]; exact z.2.2
    exact (hLinear z.1.1 hStart (z.2.val-a) hEnd).trans hTime
  have hBackwardValue : ∀ q : ClosedBand f a b,
      interiorFunction f (flow V (q.1,a-interiorFunction f q.1)) = a := by
    intro q
    have hTime : interiorFunction f q.1+(a-interiorFunction f q.1) = a := by ring
    have hEnd : interiorFunction f q.1+(a-interiorFunction f q.1) ∈ Icc a b := by
      rw [hTime]; exact ⟨le_rfl,hab.le⟩
    exact (hLinear q.1 q.2 (a-interiorFunction f q.1) hEnd).trans hTime
  let F : Level f a × ↥(Icc a b) → ClosedBand f a b := fun z =>
    ⟨flow V (z.1.1,z.2.val-a),by rw [hForwardValue z]; exact z.2.2⟩
  let G : ClosedBand f a b → Level f a × ↥(Icc a b) := fun q =>
    (⟨flow V (q.1,a-interiorFunction f q.1),hBackwardValue q⟩,
      ⟨interiorFunction f q.1,q.2⟩)
  have hGF : LeftInverse G F := by
    intro z
    apply Prod.ext
    · apply Subtype.ext
      change flow V (flow V (z.1.1,z.2.val-a),
        a-interiorFunction f (flow V (z.1.1,z.2.val-a))) = z.1.1
      rw [hForwardValue z,← hAdd z.1.1 (z.2.val-a) (a-z.2.val)]
      have hTime : (z.2.val-a)+(a-z.2.val) = 0 := by ring
      rw [hTime,hZero z.1.1]
    · apply Subtype.ext
      exact hForwardValue z
  have hFG : RightInverse G F := by
    intro q
    apply Subtype.ext
    change flow V (flow V (q.1,a-interiorFunction f q.1),interiorFunction f q.1-a) = q.1
    rw [← hAdd q.1 (a-interiorFunction f q.1) (interiorFunction f q.1-a)]
    have hTime : (a-interiorFunction f q.1)+(interiorFunction f q.1-a) = 0 := by ring
    rw [hTime,hZero q.1]
  have hFc : Continuous F := by
    have hParam : Continuous (fun z : Level f a × ↥(Icc a b) => (z.1.1,z.2.val-a)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const)
    exact (hSmooth.continuous.comp hParam).subtype_mk _
  have hGc : Continuous G := by
    have hValue : Continuous (fun q : ClosedBand f a b => interiorFunction f q.1) :=
      (interiorFunction_contMDiff f).continuous.comp continuous_subtype_val
    have hBack : Continuous (fun q : ClosedBand f a b => flow V (q.1,a-interiorFunction f q.1)) :=
      hSmooth.continuous.comp (continuous_subtype_val.prodMk (continuous_const.sub hValue))
    exact (hBack.subtype_mk _).prodMk (hValue.subtype_mk _)
  let e : (Level f a × ↥(Icc a b)) ≃ₜ ClosedBand f a b :=
    { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG,
      continuous_toFun := hFc, continuous_invFun := hGc }
  exact ⟨e,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- The fully displayed output existence proposition. No flow, collar, finite
handle or genus conclusion is an input structure field. -/
def RegularBandFlowConclusion
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (a b : ℝ) : Prop :=
  ∃ (δ : ℝ) (N K : Set (SurfaceInterior S))
    (V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q)
    (e : (Level f a × ↥(Icc a b)) ≃ₜ ClosedBand f a b),
    0 < δ ∧ b+δ < 1 ∧ IsOpen N ∧
    interiorBand f (a-δ) (b+δ) ⊆ N ∧ IsCompact K ∧
    (∀ q ∉ K, V q = 0) ∧
    ContMDiff ordinaryModel ordinaryModel.tangent ∞
      (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (SurfaceInterior S))) ∧
    (∀ q ∈ N, mvfderiv ordinaryModel (interiorFunction f) q (V q) = 1) ∧
    (∀ q, maximalIntegralCurveInterval V q = univ) ∧
    (∀ q, IsMIntegralCurve (fun t => flow V (q,t)) V) ∧
    ContMDiff (ordinaryModel.prod 𝓘(ℝ)) ordinaryModel ∞ (flow V) ∧
    ContMDiff ordinaryModel ordinaryModel ∞
      (fun q => flow V (q,a-interiorFunction f q)) ∧
    (∀ q : SurfaceInterior S, interiorFunction f q ∈ Icc a b →
      ∀ t : ℝ, interiorFunction f q+t ∈ Icc a b →
        interiorFunction f (flow V (q,t)) = interiorFunction f q+t) ∧
    (∀ z : Level f a × ↥(Icc a b),
      (e z).1 = flow V (z.1.1,z.2.val-a)) ∧
    (∀ q : ClosedBand f a b,
      (e.symm q).1.1 = flow V (q.1,a-interiorFunction f q.1)) ∧
    (∀ q : ClosedBand f a b, (e.symm q).2.val = interiorFunction f q.1)

/-- Every actual compact native smooth surface admits genuine all-time
normalized regular-band transport. All buffer, field, support, time-domain,
closed-endpoint coverage, inverse and surjectivity obligations are constructed. -/
theorem exists_regular_band_flow
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    RegularBandFlowConclusion f a b := by
  obtain ⟨δ,hδ,hbδ,hInside,hBuffer,hReg⟩ := exists_regular_buffer f hBoundary hab hb hRegular
  let K₀ : Set S := f ⁻¹' Icc (a-δ) (b+δ)
  have hK₀ : IsCompact K₀ := (isClosed_Icc.preimage f.contMDiff.continuous).isCompact
  obtain ⟨N,K,V,hN,hKN,hK,hZeroV,hV,hNormalize⟩ :=
    exists_compactly_supported_normalized_field f K₀ hK₀ hInside (fun p hp => hReg p hp)
  have hBandN : interiorBand f (a-δ) (b+δ) ⊆ N := hKN
  obtain ⟨hComplete,hIntegral,hSmooth,hZero,hAdd⟩ := compact_support_flow V hV K hK hZeroV
  have hLinear : ∀ q : SurfaceInterior S, interiorFunction f q ∈ Icc a b →
      ∀ t : ℝ, interiorFunction f q+t ∈ Icc a b →
        interiorFunction f (flow V (q,t)) = interiorFunction f q+t :=
    fun q hq t ht => flow_value_linear f V hIntegral hZero hδ N hBandN hNormalize q hq t ht
  obtain ⟨e,heF,heG,heValue⟩ := closed_band_homeomorph f V hSmooth hZero hAdd hab hLinear
  have hBack : ContMDiff ordinaryModel ordinaryModel ∞
      (fun q => flow V (q,a-interiorFunction f q)) :=
    hSmooth.comp (contMDiff_id.prodMk (contMDiff_const.sub (interiorFunction_contMDiff f)))
  exact ⟨δ,N,K,V,e,hδ,hbδ,hN,hBandN,hK,hZeroV,hV,hNormalize,hComplete,hIntegral,
    hSmooth,hBack,hLinear,heF,heG,heValue⟩

/-- The original actual level carrier and topology. -/
abbrev OriginalLevel (f : S → ℝ) (a : ℝ) := {p : S // f p = a}

/-- The original actual closed band carrier and topology. -/
abbrev OriginalBand (f : S → ℝ) (a b : ℝ) := {p : S // f p ∈ Icc a b}

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
private theorem interior_of_value_lt_one (f : S → ℝ)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {p : S} (hp : f p < 1) : boundaryModel.IsInteriorPoint p := by
  apply (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mpr
  intro hb
  rw [hBoundary p hb] at hp
  exact lt_irrefl 1 hp

omit [T2Space S] [CompactSpace S] in
/-- The genuine original level is homeomorphic to its actual interior lift;
no topology or native structure of the original surface is replaced. -/
def originalLevelInteriorHomeomorph (f : S → ℝ)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a : ℝ} (ha : a < 1) : OriginalLevel f a ≃ₜ Level f a where
  toFun p := ⟨⟨p.1,interior_of_value_lt_one f hBoundary (by rw [p.2]; exact ha)⟩,p.2⟩
  invFun q := ⟨q.1.1,q.2⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv q := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

omit [T2Space S] [CompactSpace S] in
/-- The whole genuine original band is homeomorphic to its interior lift. -/
def originalBandInteriorHomeomorph (f : S → ℝ)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hb : b < 1) : OriginalBand f a b ≃ₜ ClosedBand f a b where
  toFun p := ⟨⟨p.1,interior_of_value_lt_one f hBoundary (p.2.2.trans_lt hb)⟩,p.2⟩
  invFun q := ⟨q.1.1,q.2⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv q := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The actual original surface consumes the whole generated regular-band
homeomorphism, and both ambient transport expressions are genuinely native
smooth into that original half-plane-model surface. -/
theorem exists_original_regular_band_homeomorph
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    ∃ (V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q)
      (e : (OriginalLevel f a × ↥(Icc a b)) ≃ₜ OriginalBand f a b),
      ContMDiff ordinaryModel ordinaryModel.tangent ∞
        (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (SurfaceInterior S))) ∧
      (∀ q, maximalIntegralCurveInterval V q = univ) ∧
      ContMDiff (ordinaryModel.prod 𝓘(ℝ)) boundaryModel ∞
        (fun z => (flow V z : S)) ∧
      ContMDiff ordinaryModel boundaryModel ∞
        (fun q => (flow V (q,a-interiorFunction f q) : S)) ∧
      (∀ z : OriginalLevel f a × ↥(Icc a b),
        (e z).1 = (flow V ((originalLevelInteriorHomeomorph f hBoundary
          (hab.trans hb) z.1).1,z.2.val-a) : S)) ∧
      (∀ q : OriginalBand f a b,
        (e.symm q).1.1 = (flow V ((originalBandInteriorHomeomorph f hBoundary hb q).1,
          a-f q.1) : S)) ∧
      (∀ q : OriginalBand f a b, (e.symm q).2.val = f q.1) := by
  obtain ⟨δ,N,K,V,eI,hδ,hbδ,hN,hBand,hK,hZeroV,hV,hNorm,hDomain,hIntegral,hSmooth,
    hBack,hLinear,heF,heG,heTime⟩ := exists_regular_band_flow f hBoundary hab hb hRegular
  let eL := originalLevelInteriorHomeomorph f hBoundary (hab.trans hb)
  let eB := originalBandInteriorHomeomorph f hBoundary (a := a) hb
  let e := ((eL.prodCongr (Homeomorph.refl ↥(Icc a b))).trans eI).trans eB.symm
  refine ⟨V,e,hV,hDomain,interior_inclusion_contMDiff.comp hSmooth,
    interior_inclusion_contMDiff.comp hBack,?_,?_,?_⟩
  · intro z
    exact congrArg (Subtype.val : SurfaceInterior S → S) (heF (eL z.1,z.2))
  · intro q
    exact congrArg (Subtype.val : SurfaceInterior S → S) (heG (eB q))
  · intro q
    exact heTime (eB q)

/-- Empty levels and bands are handled by the actual constructed inverse;
nonemptiness is never added as an existence assumption. -/
theorem empty_level_iff_empty_band
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    IsEmpty (OriginalLevel f a) ↔ IsEmpty (OriginalBand f a b) := by
  obtain ⟨V,e,hV,hDomain,hSmooth,hBack,heF,heG,heTime⟩ :=
    exists_original_regular_band_homeomorph f hBoundary hab hb hRegular
  constructor
  · intro hEmpty
    let _ := hEmpty
    exact ⟨fun q => isEmptyElim (e.symm q).1⟩
  · intro hEmpty
    let _ := hEmpty
    exact ⟨fun p => isEmptyElim (e (p,⟨a,le_rfl,hab.le⟩))⟩
end KnotHolonomy.Geometry.SurfaceRegularLevelFlow