import KnotHolonomy.Geometry.SurfaceRegularLevelFlow
import KnotHolonomy.Geometry.SurfaceRegularSublevelAtlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Compactness.LocallyFinite

/-!
# Actual parameter-level transport on compact native surfaces

The augmented carrier is the genuine boundaryless product of real time and
intrinsic surface interior.  Its clock is never compactly supported.  This
module constructs transport from spatial regularity, retaining the original
surface topology and the canonical sublevel atlas supplied by its owner.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
universe u v w z
namespace KnotHolonomy.Geometry.SurfaceParameterLevelTransport
open SurfaceLocalGeometry SurfaceRelativeMorse
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

abbrev I := SurfaceInterior S
abbrev Scalar := C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯
abbrev originalParamModel := (𝓘(ℝ)).prod boundaryModel
abbrev augModel := (𝓘(ℝ)).prod ordinaryModel
abbrev ParamScalar := C^∞⟮originalParamModel, ℝ × S; 𝓘(ℝ), ℝ⟯
abbrev ParamSection := (p : ℝ × I (S := S)) → TangentSpace augModel p
abbrev SpatialSection := (p : ℝ × I (S := S)) → TangentSpace ordinaryModel p.2

def paramInclusion (p : ℝ × I (S := S)) : ℝ × S := (p.1, (p.2 : S))
def spatialD (ρ : ℝ × S → ℝ) (p : ℝ × I (S := S)) :
    TangentSpace ordinaryModel p.2 →L[ℝ] ℝ :=
  mvfderiv ordinaryModel (fun q : I (S := S) => ρ (p.1, (q : S))) p.2

def zeroSet (ρ : ℝ × S → ℝ) (lo hi : ℝ) : Set (ℝ × S) :=
  {p | p.1 ∈ Icc lo hi ∧ ρ p = 0}

def clockField (W : SpatialSection (S := S)) : ParamSection (S := S) :=
  fun p => ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (1 : ℝ), W p)
def augFlow (W : SpatialSection (S := S)) (p : (ℝ × I (S := S)) × ℝ) : ℝ × I (S := S) :=
  maximalIntegralCurve (clockField W) p.1 p.2
def step (W : SpatialSection (S := S)) (a b : ℝ) (q : I (S := S)) : I (S := S) :=
  (augFlow W ((a,q), b-a)).2

def slice (H : ParamScalar (S := S)) (t : ℝ) : Scalar (S := S) :=
  ⟨fun q => H (t,q), H.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩
def levelError (H : ParamScalar (S := S))
    (κ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (p : ℝ × S) : ℝ := H p - κ p.1
def levelErrorSmoothMap (H : ParamScalar (S := S))
    (κ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) : ParamScalar (S := S) :=
  ⟨levelError H κ, H.contMDiff.sub (κ.contMDiff.comp contMDiff_fst)⟩

/-- Clock differentiation uses the actual native tangent projection. -/
theorem clock_integralCurve_hasDerivAt
    (W : SpatialSection (S := S)) (γ : ℝ → ℝ × I (S := S))
    (t : ℝ) (hγ : HasMFDerivAt (𝓘(ℝ)) augModel γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (clockField W (γ t)))) :
    HasDerivAt (fun s => (γ s).1) 1 t := by
  have hd := (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := ordinaryModel) (γ t)).comp t hγ
  have hc := hd.hasFDerivAt.hasDerivAt
  convert! hc using 1
  change (1 : ℝ) = ((1 : ℝ) • clockField W (γ t)).1
  rw [one_smul]
  rfl

/-- At a zero spatial field, time translation with stationary space is an
actual global integral curve. -/
theorem stationary_spatial_integralCurve
    (W : SpatialSection (S := S)) (q : I (S := S))
    (hq : ∀ t : ℝ, W (t,q) = 0) (a : ℝ) :
    IsMIntegralCurve (fun s : ℝ => (a+s,q)) (clockField W) := by
  intro s
  have ht := ((hasDerivAt_id s).const_add a).hasFDerivAt.hasMFDerivAt
  have hs := hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := ordinaryModel) q s
  convert! ht.prodMk hs using 1
  simp only [clockField, hq]
  apply ContinuousLinearMap.ext
  intro v
  change v • ((1 : ℝ), (0 : TangentSpace ordinaryModel q)) = (v • (1 : ℝ), 0)
  simp only [Prod.smul_mk, smul_zero]

variable [T2Space S]
/-- The clock formula is first established only on the genuine maximal
interval. No all-time group law is used here. -/
theorem augFlow_clock_of_mem
    (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent 1
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (p : ℝ × I (S := S)) {t : ℝ}
    (ht : t ∈ maximalIntegralCurveInterval (clockField W) p) :
    (augFlow W (p,t)).1 = p.1+t := by
  let _ : IsManifold augModel 1 (ℝ × I (S := S)) :=
    IsManifold.of_le (n := ∞) (by norm_num)
  let D := maximalIntegralCurveInterval (clockField W) p
  have h0 : (0 : ℝ) ∈ D := zero_mem_maximalIntegralCurveInterval hW.contMDiffAt
  have hD : IsOpen D := isOpen_maximalIntegralCurveInterval
  let F : ℝ → ℝ := fun s => (maximalIntegralCurve (clockField W) p s).1
  have hF : ∀ s ∈ D, HasDerivAt F 1 s := by
    intro s hs
    exact clock_integralCurve_hasDerivAt W _ s
      ((isMIntegralCurveOn_maximalIntegralCurve hW s hs).hasMFDerivAt (hD.mem_nhds hs))
  have hL : ∀ s : ℝ, HasDerivAt (fun r : ℝ => p.1+r) 1 s :=
    fun s => (hasDerivAt_id s).const_add p.1
  have heq := hD.eqOn_of_deriv_eq ordConnected_maximalIntegralCurveInterval.isPreconnected
    (fun s hs => (hF s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (hL s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hF s hs).deriv, (hL s).deriv]) h0
    (by simp [F, maximalIntegralCurve_zero h0])
  exact heq ht


/-- Uniform compact spatial support is enough for the genuine augmented flow.
Completeness uses separate compact time strips at hypothetical finite
endpoints; the entire augmented trajectory is not asserted compact. -/
theorem compact_spatial_support_augmented_flow
    (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) :
    (∀ p : ℝ × I (S := S), maximalIntegralCurveInterval (clockField W) p = univ) ∧
    (∀ p : ℝ × I (S := S), IsMIntegralCurve (fun s => augFlow W (p,s)) (clockField W)) ∧
    ContMDiff (augModel.prod (𝓘(ℝ))) augModel ∞ (augFlow W) ∧
    (∀ p : ℝ × I (S := S), ∀ s : ℝ, (augFlow W (p,s)).1 = p.1+s) ∧
    (∀ p : ℝ × I (S := S), ∀ s : ℝ, (augFlow W (p,s)).2 ∈ K ∪ {p.2}) ∧
    (∀ p : ℝ × I (S := S), augFlow W (p,0) = p) ∧
    (∀ p : ℝ × I (S := S), ∀ t s : ℝ,
      augFlow W (p,t+s) = augFlow W (augFlow W (p,t),s)) ∧
    (∀ a b c : ℝ, ∀ q : I (S := S), step W b c (step W a b q) = step W a c q) ∧
    (∀ a : ℝ, ∀ q : I (S := S), step W a a q = q) := by
  let _ : IsManifold augModel 1 (ℝ × I (S := S)) :=
    IsManifold.of_le (n := ∞) (by norm_num)
  have hW1 := hW.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hStationary : ∀ p : ℝ × I (S := S), p.2 ∉ K →
      ∀ s : ℝ, maximalIntegralCurve (clockField W) p s = (p.1+s,p.2) := by
    intro p hp
    have hc := stationary_spatial_integralCurve W p.2 (fun t => hZero t p.2 hp) p.1
    have hDp : maximalIntegralCurveInterval (clockField W) p = univ :=
      (maximalIntegralCurveInterval_eq_univ_iff hW1).mpr
        ⟨fun s => (p.1+s,p.2),by simp,hc⟩
    have hMp : IsMIntegralCurve (maximalIntegralCurve (clockField W) p) (clockField W) := by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← hDp]
      exact isMIntegralCurveOn_maximalIntegralCurve hW1
    have heq : maximalIntegralCurve (clockField W) p = (fun s => (p.1+s,p.2)) :=
      isMIntegralCurve_eq_of_contMDiff (fun _ => BoundarylessManifold.isInteriorPoint)
        hW1 hMp hc (t₀ := 0) (by simpa using maximalIntegralCurve_zero (hDp ▸ mem_univ 0))
    intro s
    exact congrFun heq s
  have hConfined : ∀ p : ℝ × I (S := S), ∀ s ∈ maximalIntegralCurveInterval (clockField W) p,
      (maximalIntegralCurve (clockField W) p s).2 ∈ K ∪ {p.2} := by
    intro p s hs
    have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval (clockField W) p :=
      zero_mem_maximalIntegralCurveInterval hW1.contMDiffAt
    by_cases hyK : (maximalIntegralCurve (clockField W) p s).2 ∈ K
    · exact Or.inl hyK
    · let y := maximalIntegralCurve (clockField W) p s
      have hRestart : maximalIntegralCurve (clockField W) p (s+(-s)) =
          maximalIntegralCurve (clockField W) y (-s) :=
        TauCeti.maximalIntegralCurve_add hW1 hs (by simpa only [add_neg_cancel] using h0)
      have hBack : p = maximalIntegralCurve (clockField W) y (-s) := by
        simpa only [add_neg_cancel,maximalIntegralCurve_zero h0] using hRestart
      have hSpace : p.2 = y.2 := by
        have heq := congrArg Prod.snd hBack
        rw [hStationary y hyK (-s)] at heq
        exact heq
      exact Or.inr (mem_singleton_iff.mpr hSpace.symm)
  have hComplete : ∀ p : ℝ × I (S := S),
      maximalIntegralCurveInterval (clockField W) p = univ := by
    intro p
    have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval (clockField W) p :=
      zero_mem_maximalIntegralCurveInterval hW1.contMDiffAt
    have hup : ¬ BddAbove (maximalIntegralCurveInterval (clockField W) p) := by
      intro hbd
      have hb := isLUB_csSup ⟨0,h0⟩ hbd
      obtain ⟨a,ha,hb0,hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB h0 hb
      let C := Icc (p.1+sSup (maximalIntegralCurveInterval (clockField W) p)-1)
        (p.1+sSup (maximalIntegralCurveInterval (clockField W) p)+1) ×ˢ (K ∪ {p.2})
      have hC : IsCompact C := isCompact_Icc.prod (hK.union isCompact_singleton)
      have hD : ∀ᶠ s in 𝓝[<] (sSup (maximalIntegralCurveInterval (clockField W) p)),
          s ∈ maximalIntegralCurveInterval (clockField W) p :=
        mem_of_superset (Ioo_mem_nhdsLT (ha.trans hb0)) hsub
      have hNear : ∀ᶠ s in 𝓝[<] (sSup (maximalIntegralCurveInterval (clockField W) p)),
          s ∈ Ioo (sSup (maximalIntegralCurveInterval (clockField W) p)-1)
            (sSup (maximalIntegralCurveInterval (clockField W) p)+1) :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Ioo_mem_nhds (by linarith) (by linarith))
      have hEscape := eventually_notMem_nhdsLT_maximalIntegralCurve hW1 h0 hb hC
      obtain ⟨s,⟨hsD,hsNear⟩,hsOut⟩ := ((hD.and hNear).and hEscape).exists
      apply hsOut
      refine ⟨?_,hConfined p s hsD⟩
      rw [show (maximalIntegralCurve (clockField W) p s).1 = p.1+s from
        augFlow_clock_of_mem W hW1 p hsD]
      constructor <;> linarith [hsNear.1,hsNear.2]
    have hlow : ¬ BddBelow (maximalIntegralCurveInterval (clockField W) p) := by
      intro hbd
      have ha := isGLB_csInf ⟨0,h0⟩ hbd
      obtain ⟨b,hb,ha0,hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB h0 ha
      let C := Icc (p.1+sInf (maximalIntegralCurveInterval (clockField W) p)-1)
        (p.1+sInf (maximalIntegralCurveInterval (clockField W) p)+1) ×ˢ (K ∪ {p.2})
      have hC : IsCompact C := isCompact_Icc.prod (hK.union isCompact_singleton)
      have hD : ∀ᶠ s in 𝓝[>] (sInf (maximalIntegralCurveInterval (clockField W) p)),
          s ∈ maximalIntegralCurveInterval (clockField W) p :=
        mem_of_superset (Ioo_mem_nhdsGT (ha0.trans hb)) hsub
      have hNear : ∀ᶠ s in 𝓝[>] (sInf (maximalIntegralCurveInterval (clockField W) p)),
          s ∈ Ioo (sInf (maximalIntegralCurveInterval (clockField W) p)-1)
            (sInf (maximalIntegralCurveInterval (clockField W) p)+1) :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Ioo_mem_nhds (by linarith) (by linarith))
      have hEscape := eventually_notMem_nhdsGT_maximalIntegralCurve hW1 h0 ha hC
      obtain ⟨s,⟨hsD,hsNear⟩,hsOut⟩ := ((hD.and hNear).and hEscape).exists
      apply hsOut
      refine ⟨?_,hConfined p s hsD⟩
      rw [show (maximalIntegralCurve (clockField W) p s).1 = p.1+s from
        augFlow_clock_of_mem W hW1 p hsD]
      constructor <;> linarith [hsNear.1,hsNear.2]
    exact maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow h0 hup hlow
  have hIntegral : ∀ p : ℝ × I (S := S),
      IsMIntegralCurve (fun s => augFlow W (p,s)) (clockField W) := by
    intro p
    change IsMIntegralCurve (maximalIntegralCurve (clockField W) p) (clockField W)
    rw [isMIntegralCurve_iff_isMIntegralCurveOn, ← hComplete p]
    exact isMIntegralCurveOn_maximalIntegralCurve hW1
  have hDomain : TauCeti.maximalIntegralCurveFlowDomain (clockField W) = univ := by
    ext p
    change (p.2 ∈ maximalIntegralCurveInterval (clockField W) p.1) ↔ True
    simp only [hComplete p.1,mem_univ]
  have hSmooth : ContMDiff (augModel.prod (𝓘(ℝ))) augModel ∞ (augFlow W) := by
    unfold augFlow
    rw [← contMDiffOn_univ, ← hDomain]
    exact TauCeti.contMDiffOn_maximalIntegralCurve (v := clockField W) (n := (⊤ : ℕ∞))
      (by simp : (1 : ℕ∞) ≤ (⊤ : ℕ∞)) hW
  have hClock : ∀ p : ℝ × I (S := S), ∀ s : ℝ, (augFlow W (p,s)).1 = p.1+s :=
    fun p s => augFlow_clock_of_mem W hW1 p (hComplete p ▸ mem_univ s)
  have hFlowZero : ∀ p : ℝ × I (S := S), augFlow W (p,0) = p :=
    fun p => maximalIntegralCurve_zero (hComplete p ▸ mem_univ 0)
  have hAdd : ∀ p : ℝ × I (S := S), ∀ t s : ℝ,
      augFlow W (p,t+s) = augFlow W (augFlow W (p,t),s) :=
    fun p t s => TauCeti.maximalIntegralCurve_add hW1
      (hComplete p ▸ mem_univ t) (hComplete p ▸ mem_univ (t+s))
  refine ⟨hComplete,hIntegral,hSmooth,hClock,?_,hFlowZero,hAdd,?_,?_⟩
  · intro p s
    exact hConfined p s (hComplete p ▸ mem_univ s)
  · intro a b c q
    have hPair : augFlow W ((a,q),b-a) = (b,step W a b q) := by
      apply Prod.ext
      · rw [hClock]
        ring
      · rfl
    calc
      step W b c (step W a b q) =
          (augFlow W (augFlow W ((a,q),b-a),c-b)).2 := by rw [hPair]; rfl
      _ = (augFlow W ((a,q),(b-a)+(c-b))).2 := congrArg Prod.snd (hAdd (a,q) (b-a) (c-b)).symm
      _ = step W a c q := by
        rw [show (b-a)+(c-b) = c-a by ring]
        rfl
  · intro a q
    simp only [step,sub_self,hFlowZero]

omit [T2Space S] in
/-- The joint inclusion uses the native original product model. -/
theorem paramInclusion_contMDiff :
    ContMDiff augModel originalParamModel ∞ (paramInclusion (S := S)) :=
  contMDiff_fst.prodMk (interior_inclusion_contMDiff.comp contMDiff_snd)



/-- Each two-clock step is native smooth in the original interior atlas. -/
theorem step_contMDiff
    (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) (a b : ℝ) :
    ContMDiff ordinaryModel ordinaryModel ∞ (step W a b) := by
  have h := compact_spatial_support_augmented_flow W hW K hK hZero
  have hInsert : ContMDiff ordinaryModel (augModel.prod (𝓘(ℝ))) ∞
      (fun q : I (S := S) => ((a,q),b-a)) :=
    (contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const
  exact contMDiff_snd.comp (h.2.2.1.comp hInsert)

/-- The inverse is the literal same augmented flow with clocks exchanged. -/
def stepDiffeomorph
    (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) (a b : ℝ) :
    Diffeomorph ordinaryModel ordinaryModel (I (S := S)) (I (S := S)) ∞ :=
  let h := compact_spatial_support_augmented_flow W hW K hK hZero
  { toFun := step W a b
    invFun := step W b a
    left_inv := fun q => (h.2.2.2.2.2.2.2.1 a b a q).trans (h.2.2.2.2.2.2.2.2 a q)
    right_inv := fun q => (h.2.2.2.2.2.2.2.1 b a b q).trans (h.2.2.2.2.2.2.2.2 b q)
    contMDiff_toFun := step_contMDiff W hW K hK hZero a b
    contMDiff_invFun := step_contMDiff W hW K hK hZero b a }

/-- The native diffeomorphism has exactly the actual forward step. -/
theorem stepDiffeomorph_apply
    (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) (a b : ℝ) (q : I (S := S)) :
    stepDiffeomorph W hW K hK hZero a b q = step W a b q := rfl

/-- The native inverse has exactly the same-flow reverse step. -/
theorem stepDiffeomorph_symm_apply
    (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) (a b : ℝ) (q : I (S := S)) :
    (stepDiffeomorph W hW K hK hZero a b).symm q = step W b a q := rfl
abbrev coordModel := 𝓘(ℝ, ℝ × Plane)

/-- Time remains the identity in this genuine fixed spatial chart. -/
def parameterChart (c : I (S := S)) :
    OpenPartialHomeomorph (ℝ × I (S := S)) (ℝ × Plane) :=
  (OpenPartialHomeomorph.refl ℝ).prod (interiorChart c)

omit [T2Space S] in
/-- Native smoothness is asserted only on the true spatial chart source. -/
theorem parameterChart_contMDiffAt (c : I (S := S)) (p : ℝ × I (S := S))
    (hp : p.2 ∈ (interiorChart c).source) :
    ContMDiffAt augModel coordModel ∞ (parameterChart c) p := by
  have hsrc : p ∈ (chartAt (ModelProd ℝ Plane) ((0 : ℝ),c)).source := by
    simpa only [prodChartedSpace_chartAt,interior_chartAt,mfld_simps] using hp
  have hc := contMDiffAt_extChartAt' (I := augModel) (n := ∞) hsrc
  simpa +instances only [parameterChart,augModel,coordModel,ordinaryModel,extChartAt_prod,
    extChartAt_model_space_eq_id,extChartAt,interior_chartAt,mfld_simps,Function.comp_def,Prod.eta] using hc

omit [T2Space S] in
/-- Genuine invertibility of the augmented fixed chart differential. -/
theorem parameterChart_mfderiv_isInvertible (c : I (S := S)) (p : ℝ × I (S := S))
    (hp : p.2 ∈ (interiorChart c).source) :
    (mfderiv augModel coordModel (parameterChart c) p).IsInvertible := by
  let _ : IsManifold augModel 1 (ℝ × I (S := S)) :=
    IsManifold.of_le (n := ∞) (by norm_num)
  have hi := isInvertible_mfderiv_extChartAt (I := augModel) (x := ((0 : ℝ),c)) (y := p)
    (by simpa only [extChartAt_source,prodChartedSpace_chartAt,interior_chartAt,mfld_simps] using hp)
  simpa +instances only [parameterChart,augModel,coordModel,ordinaryModel,extChartAt_prod,
    extChartAt_model_space_eq_id,extChartAt,interior_chartAt,mfld_simps,Function.comp_def,Prod.eta] using hi

/-- The denominator is the derivative in the spatial variable only. -/
def coordinateParameterRightInverse (G : ℝ × Plane → ℝ) (v : Plane)
    (p : ℝ × Plane) : TangentSpace coordModel p :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm
    ((0 : ℝ),(fderiv ℝ (fun y => G (p.1,y)) p.2 v)⁻¹ • v)

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- OPEN-germ spatial differentiation gives joint smoothness of the true
reciprocal; there is no smoothness claim at an off-chart junk point. -/
theorem coordinateParameterRightInverse_contMDiffAt
    {G : ℝ × Plane → ℝ} (p : ℝ × Plane) (hG : ContDiffAt ℝ ∞ G p)
    (v : Plane) (hD : fderiv ℝ (fun y => G (p.1,y)) p.2 v ≠ 0) :
    ContMDiffAt coordModel coordModel.tangent ∞
      (fun q => (⟨q,coordinateParameterRightInverse G v q⟩ : TangentBundle coordModel (ℝ × Plane))) p := by
  rw [Bundle.contMDiffAt_section p]
  simp only [trivializationAt_model_space_apply]
  have hA : ContDiffAt ℝ ∞
      (fun q : ℝ × Plane => fderiv ℝ (fun y => G (q.1,y)) q.2 v) p :=
    (partialFDeriv_contDiffAt hG).clm_apply contDiffAt_const
  have hV : ContDiffAt ℝ ∞
      (fun q : ℝ × Plane => ((0 : ℝ),(fderiv ℝ (fun y => G (q.1,y)) q.2 v)⁻¹ • v)) p :=
    contDiffAt_const.prodMk ((hA.inv hD).smul contDiffAt_const)
  change ContMDiffAt coordModel coordModel ∞
    (fun q : ℝ × Plane => ((0 : ℝ),(fderiv ℝ (fun y => G (q.1,y)) q.2 v)⁻¹ • v)) p
  exact hV.contMDiffAt

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- The coordinate field is literally vertical. -/
theorem coordinateParameterRightInverse_clock
    (G : ℝ × Plane → ℝ) (v : Plane) (p : ℝ × Plane) :
    (coordinateParameterRightInverse G v p).1 = 0 := rfl

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Actual spatial differential normalization, with a nonzero denominator. -/
theorem coordinateParameterRightInverse_normalized
    (G : ℝ × Plane → ℝ) (v : Plane) (p : ℝ × Plane)
    (hD : fderiv ℝ (fun y => G (p.1,y)) p.2 v ≠ 0) :
    fderiv ℝ (fun y => G (p.1,y)) p.2 (coordinateParameterRightInverse G v p).2 = 1 := by
  change fderiv ℝ (fun y => G (p.1,y)) p.2
    ((fderiv ℝ (fun y => G (p.1,y)) p.2 v)⁻¹ • v) = 1
  rw [map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ hD

/-- Native pullback through the actual time-identity/spatial chart. -/
def localParameterChartRightInverse (ρ : ℝ × S → ℝ) (v : Plane) (c : I (S := S)) :
    ParamSection (S := S) :=
  VectorField.mpullback augModel coordModel (parameterChart c)
    (coordinateParameterRightInverse (familyCoordinates ρ c) v)

omit [T2Space S] in
/-- Joint local tangent-section smoothness of the actual pulled-back field. -/
theorem localParameterChartRightInverse_contMDiffAt
    (ρ : ParamScalar (S := S)) (v : Plane) (c : I (S := S)) (p : ℝ × I (S := S))
    (hp : p.2 ∈ (interiorChart c).source)
    (hD : fderiv ℝ (fun y => familyCoordinates ρ c (p.1,y)) (interiorChart c p.2) v ≠ 0) :
    ContMDiffAt augModel augModel.tangent ∞
      (fun q => (⟨q,localParameterChartRightInverse ρ v c q⟩ :
        TangentBundle augModel (ℝ × I (S := S)))) p := by
  have ht : (parameterChart c p).2 ∈ (interiorChart c).target := (interiorChart c).map_source hp
  have hG : ContDiffAt ℝ ∞ (familyCoordinates ρ c) (parameterChart c p) :=
    familyCoordinates_contDiffAt ρ.contMDiff c ht
  exact (coordinateParameterRightInverse_contMDiffAt (parameterChart c p) hG v hD).mpullback_vectorField_preimage (parameterChart_contMDiffAt c p hp)
      (parameterChart_mfderiv_isInvertible c p hp) (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)

omit [T2Space S] in
/-- The fixed augmented chart preserves the clock derivative exactly. -/
theorem parameterChart_clock_mfderiv (c : I (S := S)) (p : ℝ × I (S := S))
    (hp : p.2 ∈ (interiorChart c).source) (w : TangentSpace augModel p) :
    (mfderiv augModel coordModel (parameterChart c) p w).1 = w.1 := by
  have he := (parameterChart_contMDiffAt c p hp).mdifferentiableAt
    (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hcf : HasMFDerivAt coordModel (𝓘(ℝ)) (Prod.fst : ℝ × Plane → ℝ)
      (parameterChart c p) (ContinuousLinearMap.fst ℝ ℝ Plane) :=
    hasFDerivAt_fst.hasMFDerivAt
  have hc := mfderiv_comp p hcf.mdifferentiableAt he
  have hfun : (Prod.fst ∘ parameterChart c) = (Prod.fst : ℝ × I (S := S) → ℝ) := rfl
  rw [hfun,mfderiv_fst,hcf.mfderiv] at hc
  have hv := congrArg (fun L => L w) hc
  change w.1 = (mfderiv augModel coordModel (parameterChart c) p w).1 at hv
  exact hv.symm

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Joint differentiability and the vertical inclusion identify the total
coordinate derivative on the generated vector with its spatial derivative. -/
theorem coordinateParameterRightInverse_total_normalized
    {G : ℝ × Plane → ℝ} (p : ℝ × Plane) (hG : ContDiffAt ℝ ∞ G p)
    (v : Plane) (hD : fderiv ℝ (fun y => G (p.1,y)) p.2 v ≠ 0) :
    fderiv ℝ G p (coordinateParameterRightInverse G v p) = 1 := by
  have hg : DifferentiableAt ℝ G (p.1,p.2) := by
    simpa only [Prod.eta] using hG.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hp := hg.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have hn := coordinateParameterRightInverse_normalized G v p hD
  change fderiv ℝ (G ∘ Prod.mk p.1) p.2 (coordinateParameterRightInverse G v p).2 = 1 at hn
  rw [hp.fderiv] at hn
  have hv : (ContinuousLinearMap.inr ℝ ℝ Plane) (coordinateParameterRightInverse G v p).2 =
      coordinateParameterRightInverse G v p := rfl
  simpa only [Prod.eta,ContinuousLinearMap.comp_apply,hv] using hn

omit [T2Space S] in
/-- Zero clock removes the clock partial derivative, leaving exactly the
actual spatial native differential. -/
theorem spatialD_eq_augmented_of_clock_zero
    (ρ : ParamScalar (S := S)) (p : ℝ × I (S := S)) (w : TangentSpace augModel p)
    (hw : w.1 = 0) :
    spatialD ρ p w.2 = mvfderiv augModel (fun q => ρ (paramInclusion q)) p w := by
  have hρ := (ρ.contMDiff.comp paramInclusion_contMDiff).contMDiffAt (x := p)
  have hd := hρ.mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  change mfderiv ordinaryModel (𝓘(ℝ)) (fun q : I (S := S) => ρ (p.1,(q:S))) p.2 w.2 =
    mfderiv augModel (𝓘(ℝ)) (fun q => ρ (paramInclusion q)) p w
  have hs := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ)) (I' := ordinaryModel) (v := w) hd
  rw [hw,map_zero,zero_add] at hs
  exact hs.symm

omit [T2Space S] in
/-- Source/target guards, the genuine same germ, chart inverse differential
and vertical coordinate normalization prove both native output equations. -/
theorem localParameterChartRightInverse_normalized
    (ρ : ParamScalar (S := S)) (v : Plane) (c : I (S := S)) (p : ℝ × I (S := S))
    (hp : p.2 ∈ (interiorChart c).source)
    (hD : fderiv ℝ (fun y => familyCoordinates ρ c (p.1,y)) (interiorChart c p.2) v ≠ 0) :
    (localParameterChartRightInverse ρ v c p).1 = 0 ∧
      spatialD ρ p (localParameterChartRightInverse ρ v c p).2 = 1 := by
  let G := familyCoordinates ρ c
  let e := parameterChart c
  let R := localParameterChartRightInverse ρ v c
  have ht : (e p).2 ∈ (interiorChart c).target := (interiorChart c).map_source hp
  have hG : ContDiffAt ℝ ∞ G (e p) := familyCoordinates_contDiffAt ρ.contMDiff c ht
  have hPush : mfderiv augModel coordModel e p (R p) =
      coordinateParameterRightInverse G v (e p) :=
    (parameterChart_mfderiv_isInvertible c p hp).self_apply_inverse _
  have hClock : (R p).1 = 0 := by
    have h := congrArg Prod.fst hPush
    rw [parameterChart_clock_mfderiv c p hp] at h
    exact h.trans (coordinateParameterRightInverse_clock G v (e p))
  have hEq : G ∘ e =ᶠ[𝓝 p] (fun q => ρ (paramInclusion q)) := by
    have hSource : ∀ᶠ q : ℝ × I (S := S) in 𝓝 p, q.2 ∈ (interiorChart c).source :=
      continuousAt_snd.tendsto.eventually ((interiorChart c).open_source.mem_nhds hp)
    filter_upwards [hSource] with q hq
    change ρ (q.1,((interiorChart c).symm (interiorChart c q.2) : S)) = ρ (q.1,(q.2:S))
    rw [(interiorChart c).left_inv hq]
  have hDeriv : mvfderiv augModel (G ∘ e) p =
      mvfderiv augModel (fun q => ρ (paramInclusion q)) p := by
    unfold mvfderiv
    rw [hEq.mfderiv_eq]
    ext w
    rfl
  have hTotal : mvfderiv augModel (fun q => ρ (paramInclusion q)) p (R p) = 1 := by
    rw [← hDeriv,mvfderiv_comp p
      (hG.contMDiffAt.mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0))
      ((parameterChart_contMDiffAt c p hp).mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)),
      ContinuousLinearMap.comp_apply,hPush]
    have hcast : NormedSpace.fromTangentSpace (𝕜 := ℝ) (e p)
        (coordinateParameterRightInverse G v (e p)) = coordinateParameterRightInverse G v (e p) := rfl
    simpa only [coordModel,mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hcast] using
      coordinateParameterRightInverse_total_normalized (e p) hG v hD
  exact ⟨hClock,(spatialD_eq_augmented_of_clock_zero ρ p (R p) hClock).trans hTotal⟩

omit [T2Space S] in
/-- Raw spatial regularity produces an actual OPEN-germ native vertical
right inverse, jointly smooth in clock and space. -/
theorem exists_local_parameter_spatial_right_inverse
    (ρ : ParamScalar (S := S)) (p : ℝ × I (S := S)) (h0 : spatialD ρ p ≠ 0) :
    ∃ (U : Set (ℝ × I (S := S))) (R : ParamSection (S := S)),
      IsOpen U ∧ p ∈ U ∧
      ContMDiffOn augModel augModel.tangent ∞
        (fun q => (⟨q,R q⟩ : TangentBundle augModel (ℝ × I (S := S)))) U ∧
      (∀ q ∈ U, (R q).1 = 0 ∧ spatialD ρ q (R q).2 = 1) := by
  classical
  let c := p.2
  let e := interiorChart c
  let G := familyCoordinates ρ c
  have hc : c ∈ e.source := mem_chart_source Plane c
  have hy : e c ∈ e.target := e.map_source hc
  have hG : ContDiffAt ℝ ∞ G (p.1,e c) := familyCoordinates_contDiffAt ρ.contMDiff c hy
  have hG0 : ContDiffAt ℝ ∞ (fun y => G (p.1,y)) (e c) :=
    hG.comp (e c) (contDiffAt_const.prodMk contDiffAt_id)
  have he : ContMDiffAt ordinaryModel ordinaryModel ∞ e c :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := ordinaryModel) (n := ∞) c) hc
  obtain ⟨w,hw⟩ : ∃ w : TangentSpace ordinaryModel c, spatialD ρ p w ≠ 0 := by
    by_contra hn
    push Not at hn
    apply h0
    ext w
    exact hn w
  let v : Plane := mfderiv ordinaryModel ordinaryModel e c w
  have hEq : (fun y => G (p.1,y)) ∘ e =ᶠ[𝓝 c]
      (fun q : I (S := S) => ρ (p.1,(q:S))) := by
    filter_upwards [e.open_source.mem_nhds hc] with q hq
    change ρ (p.1,(e.symm (e q):S)) = ρ (p.1,(q:S))
    rw [e.left_inv hq]
  have hEqD : mvfderiv ordinaryModel ((fun y => G (p.1,y)) ∘ e) c = spatialD ρ p := by
    unfold spatialD mvfderiv
    rw [hEq.mfderiv_eq]
    ext w
    rfl
  have hD0 : fderiv ℝ (fun y => G (p.1,y)) (e c) v ≠ 0 := by
    have hVal : spatialD ρ p w = fderiv ℝ (fun y => G (p.1,y)) (e c) v := by
      rw [← hEqD,mvfderiv_comp c
        (hG0.contMDiffAt.mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0))
        (he.mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)),ContinuousLinearMap.comp_apply]
      simp only [ordinaryModel,mvfderiv_eq_fderiv]
      rfl
    exact fun hz => hw (hVal.trans hz)
  let A : ℝ × Plane → ℝ := fun y => fderiv ℝ (fun z => G (y.1,z)) y.2 v
  let P : Set (ℝ × Plane) := {y | y.2 ∈ e.target ∧ A y ≠ 0}
  have hP : IsOpen P := isOpen_iff_mem_nhds.mpr (fun y hy => by
    have hA : ContDiffAt ℝ ∞ A y :=
      (partialFDeriv_contDiffAt (familyCoordinates_contDiffAt ρ.contMDiff c hy.1)).clm_apply contDiffAt_const
    have hNear : ∀ᶠ z in 𝓝 y, A z ≠ 0 :=
      hA.continuousAt.tendsto.eventually (eventually_ne_nhds hy.2)
    have hSource : ∀ᶠ z : ℝ × Plane in 𝓝 y, z.2 ∈ e.target :=
      (e.open_target.preimage continuous_snd).mem_nhds hy.1
    exact hSource.and hNear)
  let U : Set (ℝ × I (S := S)) :=
    (parameterChart c).source ∩ (parameterChart c) ⁻¹' P
  have hU : IsOpen U := (parameterChart c).isOpen_inter_preimage hP
  have hpU : p ∈ U := ⟨⟨mem_univ _,hc⟩,hy,hD0⟩
  refine ⟨U,localParameterChartRightInverse ρ v c,hU,hpU,?_,?_⟩
  · intro q hq
    exact (localParameterChartRightInverse_contMDiffAt ρ v c q hq.1.2 hq.2.2).contMDiffWithinAt
  · intro q hq
    exact localParameterChartRightInverse_normalized ρ v c q hq.1.2 hq.2.2

omit [T2Space S] in
/-- The actual parameter inclusion is an open embedding of unchanged topologies. -/
theorem paramInclusion_isOpenEmbedding :
    Topology.IsOpenEmbedding (paramInclusion (S := S)) :=
  (Homeomorph.refl ℝ).isOpenEmbedding.prodMap (interior_inclusion_isOpenEmbedding (S := S))

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- The moving zero set is compact in the original parameter topology. -/
theorem zeroSet_isCompact [CompactSpace S] (ρ : ParamScalar (S := S)) (lo hi : ℝ) :
    IsCompact (zeroSet ρ lo hi) := by
  have hC := (isCompact_Icc (a := lo) (b := hi)).prod (isCompact_univ (X := S))
  have hZ : IsClosed {p : ℝ × S | ρ p = 0} := isClosed_eq ρ.contMDiff.continuous continuous_const
  convert hC.inter_right hZ using 1
  ext p
  simp [zeroSet]
/-- Actual ordinary time derivative on the intrinsic interior. -/
def timeD (ρ : ℝ × S → ℝ) (p : ℝ × I (S := S)) : ℝ :=
  deriv (fun t => ρ (t,(p.2:S))) p.1

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Actual joint OPEN-germ derivative on the clock vector agrees with the
ordinary derivative of the fixed-spatial slice. -/
theorem coordinate_clock_derivative_eq
    {G : ℝ × Plane → ℝ} (p : ℝ × Plane) (hG : ContDiffAt ℝ ∞ G p) :
    fderiv ℝ G p ((1 : ℝ),(0 : Plane)) = deriv (fun t => G (t,p.2)) p.1 := by
  have hg : DifferentiableAt ℝ G (p.1,p.2) := by
    simpa only [Prod.eta] using hG.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hl : HasFDerivAt (fun t : ℝ => (t,p.2)) (ContinuousLinearMap.inl ℝ ℝ Plane) p.1 :=
    hasFDerivAt_prodMk_left p.1 p.2
  have hc := hg.hasFDerivAt.comp p.1 hl
  have hunit : (ContinuousLinearMap.inl ℝ ℝ Plane) 1 = ((1 : ℝ),(0 : Plane)) := rfl
  simpa only [Function.comp_def,Prod.eta,ContinuousLinearMap.comp_apply,hunit] using hc.hasDerivAt.deriv.symm

omit [T2Space S] in
/-- Time differentiation is jointly native smooth. At each point the proof
uses a real open chart germ; no derivative is taken at a junk chart point. -/
theorem timeD_contMDiff (ρ : ParamScalar (S := S)) :
    ContMDiff augModel (𝓘(ℝ)) ∞ (timeD ρ) := by
  intro p
  let c := p.2
  let e := parameterChart c
  let G := familyCoordinates ρ c
  have hp : c ∈ (interiorChart c).source := mem_chart_source Plane c
  have ht : (e p).2 ∈ (interiorChart c).target := (interiorChart c).map_source hp
  have hG : ContDiffAt ℝ ∞ G (e p) := familyCoordinates_contDiffAt ρ.contMDiff c ht
  have hA : ContDiffAt ℝ ∞ (fun y : ℝ × Plane => fderiv ℝ G y ((1 : ℝ),(0 : Plane))) (e p) :=
    (hG.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffAt_const
  have hComp : ContMDiffAt augModel (𝓘(ℝ)) ∞
      (fun q => fderiv ℝ G (e q) ((1 : ℝ),(0 : Plane))) p :=
    hA.contMDiffAt.comp p (parameterChart_contMDiffAt c p hp)
  have hEq : timeD ρ =ᶠ[𝓝 p] (fun q => fderiv ℝ G (e q) ((1 : ℝ),(0 : Plane))) := by
    have hSource : ∀ᶠ q : ℝ × I (S := S) in 𝓝 p, q.2 ∈ (interiorChart c).source :=
      continuousAt_snd.tendsto.eventually ((interiorChart c).open_source.mem_nhds hp)
    filter_upwards [hSource] with q hq
    have hqt : (e q).2 ∈ (interiorChart c).target := (interiorChart c).map_source hq
    have hqG : ContDiffAt ℝ ∞ G (e q) := familyCoordinates_contDiffAt ρ.contMDiff c hqt
    have hfun : (fun t => G (t,(e q).2)) = (fun t => ρ (t,(q.2:S))) := by
      funext t
      change ρ (t,((interiorChart c).symm (interiorChart c q.2):S)) = ρ (t,(q.2:S))
      rw [(interiorChart c).left_inv hq]
    rw [coordinate_clock_derivative_eq (e q) hqG,hfun]
    rfl
  exact hComp.congr_of_eventuallyEq hEq
def timeBufferWidth (lo hi : ℝ) : ℝ := min (-lo) (hi-1)/4

def timeCutoff (σ t : ℝ) : ℝ :=
  Real.smoothTransition ((t+2*σ)/σ) * Real.smoothTransition ((1+2*σ-t)/σ)

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Actual strict inner and support buffers are generated from raw endpoint guards. -/
theorem timeBufferWidth_spec {lo hi : ℝ} (hlo : lo < 0) (hhi : 1 < hi) :
    0 < timeBufferWidth lo hi ∧ lo < -2*timeBufferWidth lo hi ∧
      1+2*timeBufferWidth lo hi < hi := by
  have hm : 0 < min (-lo) (hi-1) := lt_min (by linarith) (by linarith)
  have hml := min_le_left (-lo) (hi-1)
  have hmr := min_le_right (-lo) (hi-1)
  dsimp [timeBufferWidth]
  constructor
  · positivity
  · constructor <;> linarith

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- The actual real cutoff is globally smooth in time. -/
theorem timeCutoff_contDiff (σ : ℝ) : ContDiff ℝ ∞ (timeCutoff σ) := by
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (hT.comp ((contDiff_id.add contDiff_const).div_const σ)).mul
    (hT.comp ((contDiff_const.sub contDiff_id).div_const σ))

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Genuine closed plateau contains an open neighbourhood of [0,1]. -/
theorem timeCutoff_one {σ t : ℝ} (hσ : 0 < σ) (ht : t ∈ Icc (-σ) (1+σ)) :
    timeCutoff σ t = 1 := by
  have hl : Real.smoothTransition ((t+2*σ)/σ) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hσ]
    linarith [ht.1]
  have hr : Real.smoothTransition ((1+2*σ-t)/σ) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hσ]
    linarith [ht.2]
  simp only [timeCutoff,hl,hr,mul_one]

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- The true support closure has a fixed compact time bound. -/
theorem timeCutoff_tsupport_subset {σ : ℝ} (hσ : 0 < σ) :
    tsupport (timeCutoff σ) ⊆ Icc (-2*σ) (1+2*σ) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  constructor
  · by_contra hlo
    have hT : Real.smoothTransition ((t+2*σ)/σ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le)
    apply ht
    simp only [timeCutoff,hT,zero_mul]
  · by_contra hhi
    have hT : Real.smoothTransition ((1+2*σ-t)/σ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le)
    apply ht
    simp only [timeCutoff,hT,mul_zero]

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Compact time support is proved, not assumed from closedness alone. -/
theorem timeCutoff_hasCompactSupport {σ : ℝ} (hσ : 0 < σ) :
    HasCompactSupport (timeCutoff σ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (timeCutoff_tsupport_subset hσ)
omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- A genuine scalar-strip barrier on both signed closed time segments.
The whole closed segment lies strictly inside the supplied time buffer, so
no arbitrary neighbourhood exit is identified with a scalar-level hit. -/
theorem scalar_zero_barrier_closed_interval
    {F : ℝ → ℝ} (hF : Continuous F) {a b η t : ℝ}
    (hη : 0 < η) (ha : a < min 0 t) (hb : max 0 t < b) (h0 : F 0 = 0)
    (hDeriv : ∀ s ∈ Ioo a b, F s ∈ Ioo (-η) η → HasDerivAt F 0 s) :
    F t = 0 := by
  let P := Ioo a b ∩ F ⁻¹' Ioo (-η) η
  let Q := connectedComponentIn P 0
  have hP : IsOpen P := isOpen_Ioo.inter (isOpen_Ioo.preimage hF)
  have h0P : (0 : ℝ) ∈ P := by
    refine ⟨⟨ha.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hb⟩,?_⟩
    change F 0 ∈ Ioo (-η) η
    rw [h0]
    constructor <;> linarith
  have h0Q : (0 : ℝ) ∈ Q := mem_connectedComponentIn h0P
  have hQOpen : IsOpen Q := hP.connectedComponentIn
  have hQPre : IsPreconnected Q := isPreconnected_connectedComponentIn
  have hQP : Q ⊆ P := connectedComponentIn_subset P 0
  have hL : ∀ s : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := fun s => hasDerivAt_const s 0
  have hEq : EqOn F (fun _ => 0) Q := hQOpen.eqOn_of_deriv_eq hQPre
    (fun s hs => (hDeriv s (hQP hs).1 (hQP hs).2).differentiableAt.differentiableWithinAt)
    (fun s _ => (hL s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hDeriv s (hQP hs).1 (hQP hs).2).deriv,(hL s).deriv]) h0Q h0
  have hEqClosure : closure Q ⊆ {s : ℝ | F s = 0} :=
    closure_minimal hEq (isClosed_eq hF continuous_const)
  let D := Icc (min 0 t) (max 0 t)
  have h0D : (0 : ℝ) ∈ D := ⟨min_le_left _ _,le_max_left _ _⟩
  have htD : t ∈ D := ⟨min_le_right _ _,le_max_right _ _⟩
  have hBoundaryClosure : closure Q ∩ D ⊆ Q := by
    intro s hs
    have hsP : s ∈ P := by
      refine ⟨⟨ha.trans_le hs.2.1,hs.2.2.trans_lt hb⟩,?_⟩
      change F s ∈ Ioo (-η) η
      rw [hEqClosure hs.1]
      constructor <;> linarith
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

def coordinateClock (p : ℝ × Plane) : TangentSpace coordModel p :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm ((1 : ℝ),(0 : Plane))

def baseClockField : ParamSection (S := S) := clockField (fun _ => 0)

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- The real model clock is a genuine globally smooth coordinate section. -/
theorem coordinateClock_contMDiff :
    ContMDiff coordModel coordModel.tangent ∞
      (fun p => (⟨p,coordinateClock p⟩ : TangentBundle coordModel (ℝ × Plane))) := by
  intro p
  rw [Bundle.contMDiffAt_section p]
  simp only [trivializationAt_model_space_apply]
  change ContMDiffAt coordModel coordModel ∞ (fun _ : ℝ × Plane => ((1 : ℝ),(0 : Plane))) p
  exact contMDiffAt_const

omit [T2Space S] in
/-- The fixed spatial chart differential sends the native clock to the
literal coordinate clock. Spatial differentiability is used only on source. -/
theorem parameterChart_baseClock_push (c : I (S := S)) (p : ℝ × I (S := S))
    (hp : p.2 ∈ (interiorChart c).source) :
    mfderiv augModel coordModel (parameterChart c) p (baseClockField p) =
      coordinateClock (parameterChart c p) := by
  have hd := (parameterChart_contMDiffAt c p hp).mdifferentiableAt
    (by norm_num : (∞ : ℕ∞ω) ≠ 0)
  have hs := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ)) (I' := ordinaryModel) (v := baseClockField p) hd
  have hl : mfderiv (𝓘(ℝ)) coordModel
      (fun t : ℝ => parameterChart c (t,p.2)) p.1 = ContinuousLinearMap.inl ℝ ℝ Plane := by
    change mfderiv (𝓘(ℝ)) coordModel (fun t : ℝ => (t,interiorChart c p.2)) p.1 = _
    exact (hasFDerivAt_prodMk_left p.1 (interiorChart c p.2)).hasMFDerivAt.mfderiv
  simp only [baseClockField,clockField,map_zero,add_zero] at hs
  rw [hl] at hs
  have hu : (ContinuousLinearMap.inl ℝ ℝ Plane)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1) =
      coordinateClock (parameterChart c p) := rfl
  exact hs.trans hu

omit [T2Space S] in
/-- The native clock section is proved smooth via its actual local chart
pullback. No global spatial frame or compact augmented support is assumed. -/
theorem baseClockField_contMDiff :
    ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,baseClockField p⟩ : TangentBundle augModel (ℝ × I (S := S)))) := by
  intro p
  let c := p.2
  let L := VectorField.mpullback augModel coordModel (parameterChart c) coordinateClock
  have hp : p.2 ∈ (interiorChart c).source := mem_chart_source Plane c
  have hL : ContMDiffAt augModel augModel.tangent ∞
      (fun q => (⟨q,L q⟩ : TangentBundle augModel (ℝ × I (S := S)))) p :=
    (coordinateClock_contMDiff.contMDiffAt (x := parameterChart c p)).mpullback_vectorField_preimage
      (parameterChart_contMDiffAt c p hp) (parameterChart_mfderiv_isInvertible c p hp)
      (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)
  have hEq : (fun q => (⟨q,baseClockField q⟩ : TangentBundle augModel (ℝ × I (S := S)))) =ᶠ[𝓝 p]
      (fun q => (⟨q,L q⟩ : TangentBundle augModel (ℝ × I (S := S)))) := by
    have hSource : ∀ᶠ q : ℝ × I (S := S) in 𝓝 p, q.2 ∈ (interiorChart c).source :=
      continuousAt_snd.tendsto.eventually ((interiorChart c).open_source.mem_nhds hp)
    filter_upwards [hSource] with q hq
    congr 1
    change baseClockField q = (mfderiv augModel coordModel (parameterChart c) q).inverse
      (coordinateClock (parameterChart c q))
    rw [← parameterChart_baseClock_push c q hq]
    exact ((parameterChart_mfderiv_isInvertible c q hq).inverse_apply_self _).symm
  exact hL.congr_of_eventuallyEq hEq

def generatedSpatialField (ρ : ℝ × S → ℝ) (σ : ℝ) (R : ParamSection (S := S)) :
    SpatialSection (S := S) := fun p => (timeCutoff σ p.1 * (-timeD ρ p)) • (R p).2

omit [T2Space S] in
/-- The actual generated augmented field is the genuine clock plus a smooth
weighted vertical section; the right inverse remains an internally generated
output in the principal theorem. -/
theorem generatedSpatialField_contMDiff
    (ρ : ParamScalar (S := S)) (σ : ℝ) (R : ParamSection (S := S))
    (hR : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,R p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (hClock : ∀ p, (R p).1 = 0) :
    ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField (generatedSpatialField ρ σ R) p⟩ :
        TangentBundle augModel (ℝ × I (S := S)))) := by
  let B : (ℝ × I (S := S)) → ℝ := fun p => timeCutoff σ p.1 * (-timeD ρ p)
  have hB : ContMDiff augModel (𝓘(ℝ)) ∞ B :=
    ((timeCutoff_contDiff σ).contMDiff.comp contMDiff_fst).mul (timeD_contMDiff ρ).neg
  have hWeighted := hB.smul_section hR
  have hAdd := baseClockField_contMDiff.add_section hWeighted
  have hEq : baseClockField + B • R =
      clockField (generatedSpatialField ρ σ R) := by
    funext p
    apply Prod.ext
    · change (1 : ℝ) + B p • (R p).1 = (1 : ℝ)
      rw [hClock p,smul_zero,add_zero]
    · change 0 + B p • (R p).2 = B p • (R p).2
      rw [zero_add]
  rw [hEq] at hAdd
  exact hAdd

omit [T2Space S] in
/-- The parameter support produces a uniform genuine compact SPATIAL support. -/
theorem generatedSpatialField_compact_spatial_support
    (ρ : ℝ × S → ℝ) (σ : ℝ) (R : ParamSection (S := S))
    (K : Set (ℝ × I (S := S))) (hK : IsCompact K) (hZero : ∀ p ∉ K, R p = 0) :
    IsCompact (Prod.snd '' K) ∧
      ∀ t : ℝ, ∀ q ∉ Prod.snd '' K, generatedSpatialField ρ σ R (t,q) = 0 := by
  refine ⟨hK.image continuous_snd,?_⟩
  intro t q hq
  have hp : (t,q) ∉ K := fun h => hq ⟨(t,q),h,rfl⟩
  simp only [generatedSpatialField,hZero (t,q) hp,Prod.snd_zero,smul_zero]

omit [T2Space S] in
/-- Actual scalar chain rule along the same native augmented integral curve. -/
theorem augmented_error_hasDerivAt
    (ρ : ParamScalar (S := S)) (W : SpatialSection (S := S))
    (γ : ℝ → ℝ × I (S := S)) (hγ : IsMIntegralCurve γ (clockField W)) (t : ℝ) :
    HasDerivAt (fun s => ρ (paramInclusion (γ s)))
      (mvfderiv augModel (fun p => ρ (paramInclusion p)) (γ t) (clockField W (γ t))) t := by
  have hd := (ρ.contMDiff.comp paramInclusion_contMDiff).contMDiffAt (x := γ t)
  have hc := (hd.mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt.comp t (hγ t)
  have hf := hc.hasFDerivAt.hasDerivAt
  convert! hf using 1
  change (mfderiv augModel (𝓘(ℝ)) (fun p => ρ (paramInclusion p)) (γ t)) (clockField W (γ t)) =
    (mfderiv augModel (𝓘(ℝ)) (fun p => ρ (paramInclusion p)) (γ t)) ((1 : ℝ) • clockField W (γ t))
  rw [one_smul]

omit [T2Space S] in
/-- The genuine native product differential on (1,W) splits into ordinary
time derivative plus the spatial differential; no joint normalization occurs. -/
theorem augmented_clockField_error_derivative
    (ρ : ParamScalar (S := S)) (W : SpatialSection (S := S)) (p : ℝ × I (S := S)) :
    mvfderiv augModel (fun q => ρ (paramInclusion q)) p (clockField W p) =
      timeD ρ p + spatialD ρ p (W p) := by
  have hC : ContDiff ℝ ∞ (fun t : ℝ => ρ (t,(p.2:S))) :=
    (ρ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hc : HasDerivAt (fun t : ℝ => ρ (t,(p.2:S))) (timeD ρ p) p.1 :=
    (hC.contDiffAt.differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)).hasDerivAt
  have ht : mfderiv (𝓘(ℝ)) (𝓘(ℝ)) (fun t : ℝ => ρ (t,(p.2:S))) p.1
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1) = timeD ρ p := by
    rw [hc.hasFDerivAt.hasMFDerivAt.mfderiv]
    change (1 : ℝ) • timeD ρ p = timeD ρ p
    rw [one_smul]
  have hd := (ρ.contMDiff.comp paramInclusion_contMDiff).contMDiffAt (x := p)
  have hs := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ)) (I' := ordinaryModel)
    (v := clockField W p) (hd.mdifferentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0))
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ (paramInclusion p)))
    (mfderiv augModel (𝓘(ℝ)) (fun q => ρ (paramInclusion q)) p (clockField W p)) =
      timeD ρ p + spatialD ρ p (W p)
  have hs' : mfderiv augModel (𝓘(ℝ)) (fun q => ρ (paramInclusion q)) p (clockField W p) =
      mfderiv (𝓘(ℝ)) (𝓘(ℝ)) (fun t : ℝ => ρ (t,(p.2:S))) p.1
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1) +
      mfderiv ordinaryModel (𝓘(ℝ)) (fun q : I (S := S) => ρ (p.1,(q:S))) p.2 (W p) := by
    simpa only [Function.comp_def,paramInclusion,clockField] using hs
  rw [hs',map_add]
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ (paramInclusion p)))
    (mfderiv (𝓘(ℝ)) (𝓘(ℝ)) (fun t : ℝ => ρ (t,(p.2:S))) p.1
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1)) + spatialD ρ p (W p) =
        timeD ρ p + spatialD ρ p (W p)
  rw [ht]
  rfl

omit [T2Space S] in
/-- The internally generated W cancels the genuine time derivative on the
actual normalization neighbourhood and proven cutoff plateau. -/
theorem generatedSpatialField_error_derivative_zero
    (ρ : ParamScalar (S := S)) {σ : ℝ} (hσ : 0 < σ)
    (R : ParamSection (S := S)) (p : ℝ × I (S := S))
    (ht : p.1 ∈ Icc (-σ) (1+σ)) (hR : spatialD ρ p (R p).2 = 1) :
    mvfderiv augModel (fun q => ρ (paramInclusion q)) p
      (clockField (generatedSpatialField ρ σ R) p) = 0 := by
  rw [augmented_clockField_error_derivative,generatedSpatialField,map_smul,hR]
  rw [timeCutoff_one hσ ht]
  simp only [one_mul,smul_eq_mul,mul_one,add_neg_cancel]
omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Boundary level one and moving level below one force the actual compact
zero set into the original intrinsic interior. -/
theorem levelError_zeroSet_inside
    (H : ParamScalar (S := S)) (κ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (lo hi : ℝ)
    (hBoundary : ∀ t ∈ Icc lo hi, ∀ q : S,
      boundaryModel.IsBoundaryPoint q → H (t,q) = 1)
    (hBelow : ∀ t ∈ Icc lo hi, κ t < 1) :
    ∀ p ∈ zeroSet (levelErrorSmoothMap H κ) lo hi,
      boundaryModel.IsInteriorPoint p.2 := by
  intro p hp
  rw [boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hB := hBoundary p.1 hp.1 p.2 hb
  have hρ : H p - κ p.1 = 0 := hp.2
  have hBelow' := hBelow p.1 hp.1
  change H (p.1,p.2) = 1 at hB
  have hpη : (p.1,p.2) = p := Prod.eta p
  rw [hpη] at hB
  linarith

omit [T2Space S] in
/-- Subtracting a time-only scalar preserves the original spatial critical
locus. The fixed-function helper is used only to rule out a zero native
spatial differential at the specified point, never for joint smoothness. -/
theorem levelError_spatial_nonzero
    (H : ParamScalar (S := S)) (κ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (lo hi : ℝ)
    (hRegular : ∀ t ∈ Icc lo hi, ∀ q : S,
      H (t,q) = κ t → ¬IsCritical (fun x => H (t,x)) q) :
    ∀ p : ℝ × I (S := S), p.1 ∈ Icc lo hi →
      levelErrorSmoothMap H κ (paramInclusion p) = 0 →
      spatialD (levelErrorSmoothMap H κ) p ≠ 0 := by
  intro p ht h0
  have hLevel : H (p.1,(p.2:S)) = κ p.1 := sub_eq_zero.mp h0
  have hReg := hRegular p.1 ht (p.2:S) hLevel
  have hD : mvfderiv boundaryModel (slice (levelErrorSmoothMap H κ) p.1) (p.2:S) =
      mvfderiv boundaryModel (slice H p.1) (p.2:S) := by
    change mvfderiv boundaryModel
      ((slice H p.1 : S → ℝ) - fun _ : S => κ p.1) (p.2:S) = _
    rw [mvfderiv_sub ((slice H p.1).contMDiff.mdifferentiableAt (by norm_num))
      mdifferentiableAt_const,mvfderiv_const,sub_zero]
  have hErrorReg : ¬IsCritical (slice (levelErrorSmoothMap H κ) p.1) (p.2:S) := by
    intro hz
    have hz' := (mvfderiv_eq_zero_iff _ _).mpr hz
    rw [hD] at hz'
    exact hReg ((mvfderiv_eq_zero_iff _ _).mp hz')
  obtain ⟨U,V,_,hp,_,hNorm⟩ := SurfaceRegularLevelFlow.exists_local_normalized_field
    (slice (levelErrorSmoothMap H κ) p.1) p.2 hErrorReg
  intro hz
  have hN : spatialD (levelErrorSmoothMap H κ) p (V p.2) = 1 := hNorm p.2 hp
  rw [hz,zero_apply] at hN
  norm_num at hN
variable [CompactSpace S]
omit [IsManifold boundaryModel ∞ S] in
/-- Select the actual finitely many supports meeting the compact parameter
set, and rebuild a finite covering before forming any weights. The noncompact
ambient parameter manifold has no Fintype bump-cover assumption. -/
theorem exists_finite_parameter_bump_covering
    (C : Set (ℝ × S)) (hC : IsCompact C) (U : (ℝ × S) → Set (ℝ × S))
    (hU : ∀ p ∈ C, U p ∈ 𝓝 p) :
    ∃ (n : ℕ) (b : SmoothBumpCovering (Fin n) originalParamModel (ℝ × S) C),
      b.IsSubordinate U := by
  classical
  obtain ⟨κ,b,hb⟩ := SmoothBumpCovering.exists_isSubordinate originalParamModel hC.isClosed hU
  have hFinite := b.locallyFinite.finite_nonempty_inter_compact hC
  let F : Type u := {i : κ // (support (b i) ∩ C).Nonempty}
  let _ : Fintype F := hFinite.fintype
  let n := Fintype.card F
  let e : F ≃ Fin n := Fintype.equivFin F
  let b' : SmoothBumpCovering (Fin n) originalParamModel (ℝ × S) C := {
    c := fun i => b.c (e.symm i).1
    toFun := fun i => b (e.symm i).1
    c_mem' := fun i => b.c_mem' (e.symm i).1
    locallyFinite' := b.locallyFinite.comp_injective (Subtype.val_injective.comp e.symm.injective)
    eventuallyEq_one' := by
      intro p hp
      let j : F := ⟨b.ind p hp,⟨p,b.mem_support_ind p hp,hp⟩⟩
      refine ⟨e j,?_⟩
      have hIndex : (e.symm (e j)).1 = b.ind p hp := congrArg Subtype.val (e.symm_apply_apply j)
      change (b (e.symm (e j)).1 : ℝ × S → ℝ) =ᶠ[𝓝 p] 1
      rw [hIndex]
      exact b.eventuallyEq_one p hp }
  refine ⟨n,b',?_⟩
  intro i
  exact hb (e.symm i).1

open scoped Classical in
omit [CompactSpace S] in
/-- The finite rebuilt covering has the literal finite earlier-product
weights, rather than a truncation of the original infinite partition. -/
theorem finite_parameter_weight_formula {C : Set (ℝ × S)} {n : ℕ}
    (b : SmoothBumpCovering (Fin n) originalParamModel (ℝ × S) C)
    (i : Fin n) (p : ℝ × S) :
    b.toSmoothPartitionOfUnity i p =
      b i p * ∏ j ∈ Finset.univ with WellOrderingRel j i, (1-b j p) := by
  classical
  exact b.toSmoothPartitionOfUnity_eq_mul_prod i p Finset.univ (by intros; simp)

omit [CompactSpace S] in
/-- Exact finite sum identity holds at every parameter point. -/
theorem finite_parameter_weight_sum {C : Set (ℝ × S)} {n : ℕ}
    (b : SmoothBumpCovering (Fin n) originalParamModel (ℝ × S) C) (p : ℝ × S) :
    ∑ i : Fin n, b.toSmoothPartitionOfUnity i p = 1-∏ i : Fin n, (1-b i p) := by
  simpa only [finsum_eq_sum_of_fintype,finprod_eq_prod_of_fintype] using b.sum_toSmoothPartitionOfUnity_eq p

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- The actual union of open bump plateaux contains the compact set. -/
theorem finite_parameter_plateau_contains {C : Set (ℝ × S)} {n : ℕ}
    (b : SmoothBumpCovering (Fin n) originalParamModel (ℝ × S) C) :
    C ⊆ ⋃ i : Fin n, interior {p : ℝ × S | b i p = 1} := by
  intro p hp
  exact mem_iUnion.mpr ⟨b.ind p hp,mem_interior_iff_mem_nhds.mpr (b.eventuallyEq_one p hp)⟩

omit [CompactSpace S] in
/-- Sum one is proved on a genuine open neighbourhood, including actual
plateaux; it is not inferred from pointwise nonempty supports. -/
theorem finite_parameter_plateau_sum {C : Set (ℝ × S)} {n : ℕ}
    (b : SmoothBumpCovering (Fin n) originalParamModel (ℝ × S) C)
    (p : ℝ × S) (hp : p ∈ ⋃ i : Fin n, interior {q : ℝ × S | b i q = 1}) :
    ∑ i : Fin n, b.toSmoothPartitionOfUnity i p = 1 := by
  classical
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  have hbi : b i p = 1 := interior_subset (s := {q : ℝ × S | b i q = 1}) hi
  have hprod : ∏ j : Fin n, (1-b j p) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hbi]; exact sub_self 1)
  rw [finite_parameter_weight_sum b p,hprod,sub_zero]

omit [IsManifold boundaryModel ∞ S] [CompactSpace S] in
/-- Compactness comes from each genuine smooth bump support and finite union;
closedness of support alone would not suffice in real time times S. -/
theorem finite_parameter_support_isCompact {C : Set (ℝ × S)} {n : ℕ}
    (b : SmoothBumpCovering (Fin n) originalParamModel (ℝ × S) C) :
    IsCompact (⋃ i : Fin n, tsupport (b i)) :=
  isCompact_iUnion (fun i => (b i).hasCompactSupport)

/-- Actual finite parameter supports and native tangent-section gluing
produce a joint vertical spatial right inverse near the entire compact zero
set. All bump/plateau/support data are generated from raw spatial regularity. -/
theorem exists_parameter_spatial_right_inverse
    (ρ : ParamScalar (S := S)) (lo hi : ℝ)
    (hInside : ∀ p ∈ zeroSet ρ lo hi, boundaryModel.IsInteriorPoint p.2)
    (hSpatial : ∀ p : ℝ × I (S := S), p.1 ∈ Icc lo hi →
      ρ (paramInclusion p) = 0 → spatialD ρ p ≠ 0) :
    ∃ (N K : Set (ℝ × I (S := S))) (R : ParamSection (S := S)),
      IsOpen N ∧ paramInclusion ⁻¹' zeroSet ρ lo hi ⊆ N ∧ IsCompact K ∧
      (∀ p ∉ K, R p = 0) ∧
      ContMDiff augModel augModel.tangent ∞
        (fun p => (⟨p,R p⟩ : TangentBundle augModel (ℝ × I (S := S)))) ∧
      (∀ p, (R p).1 = 0) ∧ (∀ p ∈ N, spatialD ρ p (R p).2 = 1) := by
  classical
  let C := zeroSet ρ lo hi
  have hC : IsCompact C := zeroSet_isCompact ρ lo hi
  let liftZero : C → ℝ × I (S := S) := fun p => (p.1.1,⟨p.1.2,hInside p.1 p.2⟩)
  have hReg : ∀ p : C, spatialD ρ (liftZero p) ≠ 0 := by
    intro p
    exact hSpatial (liftZero p) p.2.1 p.2.2
  choose U L hU hpU hL hLN using
    (fun p : C => exists_local_parameter_spatial_right_inverse ρ (liftZero p) (hReg p))
  let Uold : (ℝ × S) → Set (ℝ × S) := fun p =>
    if hp : p ∈ C then paramInclusion '' U ⟨p,hp⟩ else univ
  have hUold : ∀ p ∈ C, Uold p ∈ 𝓝 p := by
    intro p hp
    dsimp only [Uold]
    rw [dite_eq_left hp]
    apply (paramInclusion_isOpenEmbedding.isOpenMap _ (hU ⟨p,hp⟩)).mem_nhds
    exact ⟨liftZero ⟨p,hp⟩,hpU ⟨p,hp⟩,rfl⟩
  obtain ⟨n,b,hb⟩ := exists_finite_parameter_bump_covering C hC Uold hUold
  let c : Fin n → C := fun i => ⟨b.c i,b.c_mem' i⟩
  let w := b.toSmoothPartitionOfUnity
  have hbU : ∀ i, tsupport (b i) ⊆ paramInclusion '' U (c i) := by
    intro i
    simpa only [Uold,dite_eq_left (b.c_mem' i),c] using hb i
  have hwU : ∀ i, tsupport (w i) ⊆ paramInclusion '' U (c i) := by
    intro i
    simpa only [w,Uold,dite_eq_left (b.c_mem' i),c] using hb.toSmoothPartitionOfUnity i
  let ψ : Fin n → (ℝ × I (S := S)) → ℝ := fun i p => w i (paramInclusion p)
  have hψ : ∀ i, ContMDiff augModel (𝓘(ℝ)) ∞ (ψ i) := fun i =>
    (w i).contMDiff.comp paramInclusion_contMDiff
  have hψSupp : ∀ i, tsupport (ψ i) ⊆ U (c i) := by
    intro i
    have hSupp : support (ψ i) ⊆ paramInclusion ⁻¹' tsupport (w i) := by
      intro p hp
      exact subset_closure (show paramInclusion p ∈ support (w i) from hp)
    have hTsupp : tsupport (ψ i) ⊆ paramInclusion ⁻¹' tsupport (w i) :=
      closure_minimal hSupp ((isClosed_tsupport (w i)).preimage paramInclusion_contMDiff.continuous)
    intro p hp
    obtain ⟨q,hq,hqp⟩ := hwU i (hTsupp hp)
    have heq : q = p := paramInclusion_isOpenEmbedding.isEmbedding.injective hqp
    simpa only [heq] using hq
  let R : ParamSection (S := S) := fun p => ∑ i : Fin n, ψ i p • L (c i) p
  have hWeighted : ∀ i, ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,ψ i p • L (c i) p⟩ : TangentBundle augModel (ℝ × I (S := S)))) := by
    intro i
    exact ContMDiffOn.smul_section_of_tsupport (hψ i).contMDiffOn (hU (c i))
      (hψSupp i) (hL (c i))
  have hR : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,R p⟩ : TangentBundle augModel (ℝ × I (S := S)))) := by
    simpa only [R] using ContMDiff.sum_section (s := Finset.univ) (fun i _ => hWeighted i)
  let Kold : Set (ℝ × S) := ⋃ i : Fin n, tsupport (b i)
  have hKold : IsCompact Kold := finite_parameter_support_isCompact b
  have hKoldRange : Kold ⊆ range (paramInclusion (S := S)) := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨q,_,hqp⟩ := hbU i hi
    exact ⟨q,hqp⟩
  let K := paramInclusion ⁻¹' Kold
  have hK : IsCompact K := paramInclusion_isOpenEmbedding.isEmbedding.isInducing.isCompact_preimage'
    hKold hKoldRange
  have hZero : ∀ p ∉ K, R p = 0 := by
    intro p hp
    apply Finset.sum_eq_zero
    intro i _
    have hpb : paramInclusion p ∉ tsupport (b i) := fun h => hp (mem_iUnion.mpr ⟨i,h⟩)
    have hb0 : b i (paramInclusion p) = 0 := image_eq_zero_of_notMem_tsupport hpb
    have hw0 : w i (paramInclusion p) = 0 := b.toSmoothPartitionOfUnity_zero_of_zero hb0
    simp only [ψ,hw0,zero_smul]
  let Nold : Set (ℝ × S) := ⋃ i : Fin n, interior {p : ℝ × S | b i p = 1}
  let N := paramInclusion ⁻¹' Nold
  have hN : IsOpen N := (isOpen_iUnion (fun _ => isOpen_interior)).preimage paramInclusion_contMDiff.continuous
  have hCN : paramInclusion ⁻¹' C ⊆ N := fun _ hp => finite_parameter_plateau_contains b hp
  have hSum : ∀ p ∈ N, ∑ i : Fin n, ψ i p = 1 :=
    fun p hp => finite_parameter_plateau_sum b (paramInclusion p) hp
  have hClock : ∀ p, (R p).1 = 0 := by
    intro p
    let π := ContinuousLinearMap.fst ℝ (TangentSpace (𝓘(ℝ)) p.1) (TangentSpace ordinaryModel p.2)
    change π (∑ i : Fin n, ψ i p • L (c i) p) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hψ0 : ψ i p = 0
    · simp only [hψ0,zero_smul,map_zero]
    · have hpU := hψSupp i (subset_closure hψ0)
      rw [map_smul]
      change ψ i p • (L (c i) p).1 = 0
      rw [(hLN (c i) p hpU).1,smul_zero]
  have hNormalize : ∀ p ∈ N, spatialD ρ p (R p).2 = 1 := by
    intro p hp
    let D := (spatialD ρ p).comp
      (ContinuousLinearMap.snd ℝ (TangentSpace (𝓘(ℝ)) p.1) (TangentSpace ordinaryModel p.2))
    change D (∑ i : Fin n, ψ i p • L (c i) p) = 1
    rw [map_sum]
    calc
      ∑ i : Fin n, D (ψ i p • L (c i) p) = ∑ i : Fin n, ψ i p := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hψ0 : ψ i p = 0
        · simp only [hψ0,zero_smul,map_zero]
        · have hpU := hψSupp i (subset_closure hψ0)
          rw [map_smul]
          change ψ i p * spatialD ρ p (L (c i) p).2 = ψ i p
          rw [(hLN (c i) p hpU).2,mul_one]
      _ = 1 := hSum p hp
  exact ⟨N,K,R,hN,hCN,hK,hZero,hR,hClock,hNormalize⟩
omit [T2Space S] in
/-- Compact original far set supplies a genuine scalar gap; empty far sets
are handled without selecting a nonexistent minimizing point. -/
theorem exists_parameter_zero_neighbourhood_gap
    (ρ : ParamScalar (S := S)) (lo hi : ℝ)
    (N : Set (ℝ × I (S := S))) (hN : IsOpen N)
    (hInside : ∀ p ∈ zeroSet ρ lo hi, boundaryModel.IsInteriorPoint p.2)
    (hCover : paramInclusion ⁻¹' zeroSet ρ lo hi ⊆ N) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℝ × I (S := S), p.1 ∈ Icc lo hi →
      |ρ (paramInclusion p)| ≤ 2*η → p ∈ N := by
  classical
  let Nold := paramInclusion '' N
  have hNold : IsOpen Nold := paramInclusion_isOpenEmbedding.isOpenMap N hN
  let Far := (Icc lo hi ×ˢ (univ : Set S)) ∩ Noldᶜ
  have hFar : IsCompact Far :=
    (isCompact_Icc.prod isCompact_univ).inter_right hNold.isClosed_compl
  have hNoZero : ∀ p ∈ Far, ρ p ≠ 0 := by
    intro p hp hρ
    have hpZ : p ∈ zeroSet ρ lo hi := ⟨hp.1.1,hρ⟩
    let q : ℝ × I (S := S) := (p.1,⟨p.2,hInside p hpZ⟩)
    have hqZ : q ∈ paramInclusion ⁻¹' zeroSet ρ lo hi := by
      change (p.1,p.2) ∈ zeroSet ρ lo hi
      simpa only [Prod.eta] using hpZ
    have hqN : q ∈ N := hCover hqZ
    exact hp.2 ⟨q,hqN,rfl⟩
  have hMemFar : ∀ p : ℝ × I (S := S), p.1 ∈ Icc lo hi → p ∉ N → paramInclusion p ∈ Far := by
    intro p hp hpN
    refine ⟨⟨hp,mem_univ _⟩,?_⟩
    rintro ⟨q,hq,hqp⟩
    have hqp' : q = p := paramInclusion_isOpenEmbedding.isEmbedding.injective hqp
    exact hpN (hqp' ▸ hq)
  by_cases hne : Far.Nonempty
  · obtain ⟨q,hq,hMin⟩ := hFar.exists_isMinOn hne ρ.contMDiff.continuous.abs.continuousOn
    have hm : 0 < |ρ q| := abs_pos.mpr (hNoZero q hq)
    refine ⟨|ρ q|/4,by positivity,?_⟩
    intro p hp hsmall
    by_contra hpN
    have hbound : |ρ q| ≤ |ρ (paramInclusion p)| := hMin (hMemFar p hp hpN)
    linarith
  · refine ⟨1,by norm_num,?_⟩
    intro p hp _
    by_contra hpN
    exact hne ⟨paramInclusion p,hMemFar p hp hpN⟩
omit [CompactSpace S] in
/-- The scalar-strip barrier is applied to the actual SAME augmented flow
on both signed closed clock segments. This analytic helper is not a raw
principal assumption. -/
theorem step_zero_preserved_of_scalar_strip
    (ρ : ParamScalar (S := S)) (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (hCancel : ∀ p : ℝ × I (S := S), p.1 ∈ Ioo (-σ) (1+σ) →
      |ρ (paramInclusion p)| < η →
      mvfderiv augModel (fun z => ρ (paramInclusion z)) p (clockField W p) = 0)
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (q : I (S := S)) (hq : ρ (a,(q:S)) = 0) :
    ρ (b,(step W a b q:S)) = 0 := by
  rcases compact_spatial_support_augmented_flow W hW K hK hZero with
    ⟨hDom,hCurve,hSmooth,hClock,hConf,hId,hAdd,hStep,hStepId⟩
  let γ : ℝ → ℝ × I (S := S) := fun s => augFlow W ((a,q),s)
  let F : ℝ → ℝ := fun s => ρ (paramInclusion (γ s))
  have hγ : Continuous γ := hSmooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hF : Continuous F := ρ.contMDiff.continuous.comp
    (paramInclusion_contMDiff.continuous.comp hγ)
  have hF0 : F 0 = 0 := by
    dsimp [F,γ]
    rw [hId]
    exact hq
  have hDeriv : ∀ s ∈ Ioo (-σ-a) (1+σ-a), F s ∈ Ioo (-η) η → HasDerivAt F 0 s := by
    intro s hs hFs
    have hct : (γ s).1 ∈ Ioo (-σ) (1+σ) := by
      rw [show (γ s).1 = a+s from hClock (a,q) s]
      constructor <;> linarith [hs.1,hs.2]
    have habs : |ρ (paramInclusion (γ s))| < η := abs_lt.mpr hFs
    have hd := augmented_error_hasDerivAt ρ W γ (hCurve (a,q)) s
    rw [hCancel (γ s) hct habs] at hd
    exact hd
  have hLeft : -σ-a < min 0 (b-a) := lt_min (by linarith [ha.1]) (by linarith [hb.1])
  have hRight : max 0 (b-a) < 1+σ-a := max_lt (by linarith [ha.2]) (by linarith [hb.2])
  have hResult := scalar_zero_barrier_closed_interval hF hη hLeft hRight hF0 hDeriv
  have hct : (γ (b-a)).1 = b := by
    dsimp [γ]
    rw [hClock]
    ring
  change ρ (paramInclusion (γ (b-a))) = 0 at hResult
  change ρ ((γ (b-a)).1,((γ (b-a)).2:S)) = 0 at hResult
  rw [hct] at hResult
  exact hResult
omit [CompactSpace S] in
/-- Reverse SAME-flow zero preservation yields zero iff; continuity and a
genuine intermediate-value hit then yield whole closed-sublevel and strict
sign iff. Interior critical points below the zero level are permitted. -/
theorem step_error_zero_and_sign_iff
    (ρ : ParamScalar (S := S)) (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0)
    (hZ : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q : I (S := S),
      ρ (a,(q:S)) = 0 → ρ (b,(step W a b q:S)) = 0) :
    ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q : I (S := S),
      (ρ (b,(step W a b q:S)) = 0 ↔ ρ (a,(q:S)) = 0) ∧
      (ρ (b,(step W a b q:S)) ≤ 0 ↔ ρ (a,(q:S)) ≤ 0) ∧
      (ρ (b,(step W a b q:S)) < 0 ↔ ρ (a,(q:S)) < 0) := by
  rcases compact_spatial_support_augmented_flow W hW K hK hZero with
    ⟨hDom,hCurve,hSmooth,hClock,hConf,hId,hAdd,hStep,hStepId⟩
  have hInverse : ∀ a b : ℝ, ∀ q : I (S := S), step W b a (step W a b q) = q := by
    intro a b q
    rw [hStep,hStepId]
  have hEq : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q : I (S := S),
      ρ (b,(step W a b q:S)) = 0 ↔ ρ (a,(q:S)) = 0 := by
    intro a ha b hb q
    constructor
    · intro h
      simpa only [hInverse] using hZ b hb a ha (step W a b q) h
    · exact hZ a ha b hb q
  have hLeForward : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q : I (S := S),
      ρ (a,(q:S)) ≤ 0 → ρ (b,(step W a b q:S)) ≤ 0 := by
    intro a ha b hb q hq
    by_cases hz : ρ (a,(q:S)) = 0
    · exact (hZ a ha b hb q hz).le
    have hneg : ρ (a,(q:S)) < 0 := lt_of_le_of_ne hq hz
    by_contra hbad
    have hpos : 0 < ρ (b,(step W a b q:S)) := lt_of_not_ge hbad
    let G : ℝ → ℝ := fun t => ρ (t,(step W a t q:S))
    have hStepCont : Continuous (fun t : ℝ => step W a t q) :=
      continuous_snd.comp (hSmooth.continuous.comp
        (continuous_const.prodMk (continuous_id.sub continuous_const)))
    have hG : Continuous G := ρ.contMDiff.continuous.comp
      (continuous_id.prodMk (interior_inclusion_contMDiff.continuous.comp hStepCont))
    have hGa : G a = ρ (a,(q:S)) := by simp only [G,hStepId]
    have hGb : G b = ρ (b,(step W a b q:S)) := rfl
    have h0 : (0:ℝ) ∈ uIcc (G a) (G b) := mem_uIcc_of_le
      (by rw [hGa]; exact hneg.le) (by rw [hGb]; exact hpos.le)
    obtain ⟨s,hs,hgs⟩ := intermediate_value_uIcc hG.continuousOn h0
    have hs01 : s ∈ Icc (0:ℝ) 1 := uIcc_subset_Icc ha hb hs
    have hInitial := (hEq a ha s hs01 q).mp hgs
    exact hz hInitial
  intro a ha b hb q
  have hLe : ρ (b,(step W a b q:S)) ≤ 0 ↔ ρ (a,(q:S)) ≤ 0 := by
    constructor
    · intro h
      simpa only [hInverse] using hLeForward b hb a ha (step W a b q) h
    · exact hLeForward a ha b hb q
  refine ⟨hEq a ha b hb q,hLe,?_⟩
  rw [lt_iff_le_and_ne,lt_iff_le_and_ne]
  exact and_congr hLe (not_congr (hEq a ha b hb q))
/-- Raw original scalar data and ONLY spatial regularity internally generate
W, compact spatial support, the actual all-time augmented flow, genuine
native two-clock diffeomorphisms, and whole closed-clock zero/sign iff. -/
theorem exists_generated_parameter_error_transport
    (ρ : ParamScalar (S := S)) (lo hi : ℝ) (hlo : lo < 0) (hhi : 1 < hi)
    (hInside : ∀ p ∈ zeroSet ρ lo hi, boundaryModel.IsInteriorPoint p.2)
    (hSpatial : ∀ p : ℝ × I (S := S), p.1 ∈ Icc lo hi →
      ρ (paramInclusion p) = 0 → spatialD ρ p ≠ 0) :
    ∃ (W : SpatialSection (S := S)) (K : Set (I (S := S))),
      IsCompact K ∧ (∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) ∧
      ContMDiff augModel augModel.tangent ∞
        (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × I (S := S)))) ∧
      (∀ z : ℝ × I (S := S), maximalIntegralCurveInterval (clockField W) z = univ) ∧
      (∀ a b : ℝ, ∃ e : Diffeomorph ordinaryModel ordinaryModel (I (S := S)) (I (S := S)) ∞,
        (e : I (S := S) → I (S := S)) = step W a b ∧
        (e.symm : I (S := S) → I (S := S)) = step W b a) ∧
      (∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q : I (S := S),
        (ρ (b,(step W a b q:S)) = 0 ↔ ρ (a,(q:S)) = 0) ∧
        (ρ (b,(step W a b q:S)) ≤ 0 ↔ ρ (a,(q:S)) ≤ 0) ∧
        (ρ (b,(step W a b q:S)) < 0 ↔ ρ (a,(q:S)) < 0)) := by
  obtain ⟨N,Kparam,R,hN,hCover,hKparam,hRZero,hR,hRClock,hNormalize⟩ :=
    exists_parameter_spatial_right_inverse ρ lo hi hInside hSpatial
  let σ := timeBufferWidth lo hi
  have hσspec := timeBufferWidth_spec hlo hhi
  have hσ : 0 < σ := hσspec.1
  let W := generatedSpatialField ρ σ R
  let K := Prod.snd '' Kparam
  have hWK := generatedSpatialField_compact_spatial_support ρ σ R Kparam hKparam hRZero
  have hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × I (S := S)))) :=
    generatedSpatialField_contMDiff ρ σ R hR hRClock
  obtain ⟨η,hη,hGap⟩ := exists_parameter_zero_neighbourhood_gap ρ lo hi N hN hInside hCover
  have hCancel : ∀ p : ℝ × I (S := S), p.1 ∈ Ioo (-σ) (1+σ) →
      |ρ (paramInclusion p)| < η →
      mvfderiv augModel (fun z => ρ (paramInclusion z)) p (clockField W p) = 0 := by
    intro p ht hsmall
    have htlohi : p.1 ∈ Icc lo hi := by
      constructor <;> linarith [ht.1,ht.2,hσspec.2.1,hσspec.2.2]
    have hpN : p ∈ N := hGap p htlohi (by linarith)
    exact generatedSpatialField_error_derivative_zero ρ hσ R p
      ⟨ht.1.le,ht.2.le⟩ (hNormalize p hpN)
  have hZ : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q : I (S := S),
      ρ (a,(q:S)) = 0 → ρ (b,(step W a b q:S)) = 0 := by
    intro a ha b hb q hq
    exact step_zero_preserved_of_scalar_strip ρ W hW K hWK.1 hWK.2 hσ hη hCancel ha hb q hq
  refine ⟨W,K,hWK.1,hWK.2,hW,?_,?_,?_⟩
  · exact (compact_spatial_support_augmented_flow W hW K hWK.1 hWK.2).1
  · intro a b
    exact ⟨stepDiffeomorph W hW K hWK.1 hWK.2 a b,rfl,rfl⟩
  · exact step_error_zero_and_sign_iff ρ W hW K hWK.1 hWK.2 hZ
open SurfaceRegularSublevelAtlas

omit [CompactSpace S] in
/-- Restrict the SAME native interior flow to the WHOLE canonical original
sublevel carriers. Both native smooth directions use the independently
proved ORIGINAL lift criterion and the actual native source inclusion. -/
def endpointDiffeomorph
    (f₀ f₁ : Scalar (S := S))
    (hb₀ : ∀ q : S, boundaryModel.IsBoundaryPoint q → f₀ q = 1)
    (hb₁ : ∀ q : S, boundaryModel.IsBoundaryPoint q → f₁ q = 1)
    (d₀ d₁ : ℝ) (hd₀ : d₀ < 1) (hd₁ : d₁ < 1)
    (hr₀ : ∀ q : S, f₀ q = d₀ → ¬IsCritical f₀ q)
    (hr₁ : ∀ q : S, f₁ q = d₁ → ¬IsCritical f₁ q)
    (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0)
    (hLe : ∀ q : I (S := S), f₁ (step W 0 1 q:S) ≤ d₁ ↔ f₀ (q:S) ≤ d₀) :
    letI := nativeSublevelChartedSpace f₀ hb₀ d₀ hd₀ hr₀
    letI := nativeSublevelChartedSpace f₁ hb₁ d₁ hd₁ hr₁
    Diffeomorph boundaryModel boundaryModel (Sublevel f₀ d₀) (Sublevel f₁ d₁) ∞ := by
  letI := nativeSublevelChartedSpace f₀ hb₀ d₀ hd₀ hr₀
  letI := nativeSublevelChartedSpace f₁ hb₁ d₁ hd₁ hr₁
  let j₀ := sublevelToInterior f₀ hb₀ d₀ hd₀
  let j₁ := sublevelToInterior f₁ hb₁ d₁ hd₁
  let e := stepDiffeomorph W hW K hK hZero 0 1
  have hL : ∀ q : I (S := S), step W 1 0 (step W 0 1 q) = q := fun q => e.left_inv q
  have hR : ∀ q : I (S := S), step W 0 1 (step W 1 0 q) = q := fun q => e.right_inv q
  let φ : Sublevel f₀ d₀ → Sublevel f₁ d₁ := fun q =>
    ⟨(step W 0 1 (j₀ q):S),(hLe (j₀ q)).mpr q.property⟩
  let χ : Sublevel f₁ d₁ → Sublevel f₀ d₀ := fun q =>
    ⟨(step W 1 0 (j₁ q):S),(hLe (step W 1 0 (j₁ q))).mp
      (by rw [hR]; exact q.property)⟩
  have hj₁φ : ∀ q : Sublevel f₀ d₀, j₁ (φ q) = step W 0 1 (j₀ q) :=
    fun q => Subtype.ext rfl
  have hj₀χ : ∀ q : Sublevel f₁ d₁, j₀ (χ q) = step W 1 0 (j₁ q) :=
    fun q => Subtype.ext rfl
  have hLeft : LeftInverse χ φ := by
    intro q
    apply Subtype.ext
    change (step W 1 0 (j₁ (φ q)):S) = (q:S)
    rw [hj₁φ,hL]
    rfl
  have hRight : RightInverse χ φ := by
    intro q
    apply Subtype.ext
    change (step W 0 1 (j₀ (χ q)):S) = (q:S)
    rw [hj₀χ,hR]
    rfl
  have hφ : ContMDiff boundaryModel boundaryModel ∞ φ := by
    apply (native_sublevel_lift_contMDiff_iff_original f₁ hb₁ d₁ hd₁ hr₁ boundaryModel φ).mpr
    exact interior_inclusion_contMDiff.comp
      ((step_contMDiff W hW K hK hZero 0 1).comp
        (native_sublevel_inclusion_contMDiff f₀ hb₀ d₀ hd₀ hr₀))
  have hχ : ContMDiff boundaryModel boundaryModel ∞ χ := by
    apply (native_sublevel_lift_contMDiff_iff_original f₀ hb₀ d₀ hd₀ hr₀ boundaryModel χ).mpr
    exact interior_inclusion_contMDiff.comp
      ((step_contMDiff W hW K hK hZero 1 0).comp
        (native_sublevel_inclusion_contMDiff f₁ hb₁ d₁ hd₁ hr₁))
  exact {
    toFun := φ
    invFun := χ
    left_inv := hLeft
    right_inv := hRight
    contMDiff_toFun := hφ
    contMDiff_invFun := hχ }

omit [CompactSpace S] in
/-- This is a homeomorphism in the ORIGINAL unchanged subtype topology. -/
def endpointHomeomorph
    (f₀ f₁ : Scalar (S := S))
    (hb₀ : ∀ q : S, boundaryModel.IsBoundaryPoint q → f₀ q = 1)
    (hb₁ : ∀ q : S, boundaryModel.IsBoundaryPoint q → f₁ q = 1)
    (d₀ d₁ : ℝ) (hd₀ : d₀ < 1) (hd₁ : d₁ < 1)
    (hr₀ : ∀ q : S, f₀ q = d₀ → ¬IsCritical f₀ q)
    (hr₁ : ∀ q : S, f₁ q = d₁ → ¬IsCritical f₁ q)
    (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0)
    (hLe : ∀ q : I (S := S), f₁ (step W 0 1 q:S) ≤ d₁ ↔ f₀ (q:S) ≤ d₀) :
    Sublevel f₀ d₀ ≃ₜ Sublevel f₁ d₁ :=
  letI := nativeSublevelChartedSpace f₀ hb₀ d₀ hd₀ hr₀
  letI := nativeSublevelChartedSpace f₁ hb₁ d₁ hd₁ hr₁
  (endpointDiffeomorph f₀ f₁ hb₀ hb₁ d₀ d₁ hd₀ hd₁ hr₀ hr₁ W hW K hK hZero hLe).toHomeomorph
/-- COMPLETE generic construction from original H/κ, boundary values and
spatial regularity alone. W, support, SAME-flow completeness/sign and the
canonical native whole endpoint diffeomorphism are internally produced. -/
theorem exists_regular_parameter_transport
    (H : ParamScalar (S := S))
    (κ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (lo hi : ℝ)
    (hlo : lo < 0) (hhi : 1 < hi)
    (hBoundary : ∀ t ∈ Icc lo hi, ∀ q : S,
      boundaryModel.IsBoundaryPoint q → H (t,q) = 1)
    (hBelow : ∀ t ∈ Icc lo hi, κ t < 1)
    (hRegular : ∀ t ∈ Icc lo hi, ∀ q : S,
      H (t,q) = κ t → ¬IsCritical (fun x => H (t,x)) q) :
    ∃ (W : SpatialSection (S := S)) (K : Set (I (S := S))),
      IsCompact K ∧ (∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) ∧
      ContMDiff augModel augModel.tangent ∞
        (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × I (S := S)))) ∧
      (∀ z : ℝ × I (S := S), maximalIntegralCurveInterval (clockField W) z = univ) ∧
      (∀ a b : ℝ, ∃ e : Diffeomorph ordinaryModel ordinaryModel (I (S := S)) (I (S := S)) ∞,
        (e : I (S := S) → I (S := S)) = step W a b ∧
        (e.symm : I (S := S) → I (S := S)) = step W b a) ∧
      (∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q : I (S := S),
        H (b,(step W a b q:S)) ≤ κ b ↔ H (a,(q:S)) ≤ κ a) ∧
      (∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q : I (S := S),
        H (b,(step W a b q:S)) = κ b ↔ H (a,(q:S)) = κ a) ∧
      ∃ (hb₀ : ∀ q : S, boundaryModel.IsBoundaryPoint q → slice H 0 q = 1)
        (hb₁ : ∀ q : S, boundaryModel.IsBoundaryPoint q → slice H 1 q = 1)
        (hd₀ : κ 0 < 1) (hd₁ : κ 1 < 1)
        (hr₀ : ∀ q : S, slice H 0 q = κ 0 → ¬IsCritical (slice H 0) q)
        (hr₁ : ∀ q : S, slice H 1 q = κ 1 → ¬IsCritical (slice H 1) q),
        letI := nativeSublevelChartedSpace (slice H 0) hb₀ (κ 0) hd₀ hr₀
        letI := nativeSublevelChartedSpace (slice H 1) hb₁ (κ 1) hd₁ hr₁
        ∃ d : Diffeomorph boundaryModel boundaryModel
          (Sublevel (slice H 0) (κ 0)) (Sublevel (slice H 1) (κ 1)) ∞,
          (∀ q, (d q:S) =
            (step W 0 1 (sublevelToInterior (slice H 0) hb₀ (κ 0) hd₀ q):S)) ∧
          (∀ q, (d.symm q:S) =
            (step W 1 0 (sublevelToInterior (slice H 1) hb₁ (κ 1) hd₁ q):S)) := by
  let ρ := levelErrorSmoothMap H κ
  have hInside := levelError_zeroSet_inside H κ lo hi hBoundary hBelow
  have hSpatial := levelError_spatial_nonzero H κ lo hi hRegular
  obtain ⟨W,K,hK,hZero,hW,hDom,hE,hSign⟩ :=
    exists_generated_parameter_error_transport ρ lo hi hlo hhi hInside hSpatial
  have hLe : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q : I (S := S),
      H (b,(step W a b q:S)) ≤ κ b ↔ H (a,(q:S)) ≤ κ a := by
    intro a ha b hb q
    have h := (hSign a ha b hb q).2.1
    change H (b,(step W a b q:S)) - κ b ≤ 0 ↔ H (a,(q:S)) - κ a ≤ 0 at h
    simpa only [sub_nonpos] using h
  have hEq : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ q : I (S := S),
      H (b,(step W a b q:S)) = κ b ↔ H (a,(q:S)) = κ a := by
    intro a ha b hb q
    have h := (hSign a ha b hb q).1
    change H (b,(step W a b q:S)) - κ b = 0 ↔ H (a,(q:S)) - κ a = 0 at h
    simpa only [sub_eq_zero] using h
  have ht₀ : (0:ℝ) ∈ Icc lo hi := ⟨hlo.le,by linarith⟩
  have ht₁ : (1:ℝ) ∈ Icc lo hi := ⟨by linarith,hhi.le⟩
  let hb₀ : ∀ q : S, boundaryModel.IsBoundaryPoint q → slice H 0 q = 1 := hBoundary 0 ht₀
  let hb₁ : ∀ q : S, boundaryModel.IsBoundaryPoint q → slice H 1 q = 1 := hBoundary 1 ht₁
  let hd₀ : κ 0 < 1 := hBelow 0 ht₀
  let hd₁ : κ 1 < 1 := hBelow 1 ht₁
  let hr₀ : ∀ q : S, slice H 0 q = κ 0 → ¬IsCritical (slice H 0) q := hRegular 0 ht₀
  let hr₁ : ∀ q : S, slice H 1 q = κ 1 → ¬IsCritical (slice H 1) q := hRegular 1 ht₁
  refine ⟨W,K,hK,hZero,hW,hDom,hE,hLe,hEq,hb₀,hb₁,hd₀,hd₁,hr₀,hr₁,?_⟩
  let := nativeSublevelChartedSpace (slice H 0) hb₀ (κ 0) hd₀ hr₀
  let := nativeSublevelChartedSpace (slice H 1) hb₁ (κ 1) hd₁ hr₁
  have hEndpointLe : ∀ q : I (S := S),
      slice H 1 (step W 0 1 q:S) ≤ κ 1 ↔ slice H 0 (q:S) ≤ κ 0 :=
    hLe 0 (by norm_num) 1 (by norm_num)
  refine ⟨endpointDiffeomorph (slice H 0) (slice H 1) hb₀ hb₁ (κ 0) (κ 1)
    hd₀ hd₁ hr₀ hr₁ W hW K hK hZero hEndpointLe,?_,?_⟩
  · intro q
    rfl
  · intro q
    rfl
section EndpointEquations
variable (f₀ f₁ : Scalar (S := S))
    (hb₀ : ∀ q : S, boundaryModel.IsBoundaryPoint q → f₀ q = 1)
    (hb₁ : ∀ q : S, boundaryModel.IsBoundaryPoint q → f₁ q = 1)
    (d₀ d₁ : ℝ) (hd₀ : d₀ < 1) (hd₁ : d₁ < 1)
    (hr₀ : ∀ q : S, f₀ q = d₀ → ¬IsCritical f₀ q)
    (hr₁ : ∀ q : S, f₁ q = d₁ → ¬IsCritical f₁ q)
    (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun p => (⟨p,clockField W p⟩ : TangentBundle augModel (ℝ × I (S := S)))))
    (K : Set (I (S := S))) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0)
    (hLe : ∀ q : I (S := S), f₁ (step W 0 1 q:S) ≤ d₁ ↔ f₀ (q:S) ≤ d₀)

local notation "e" => endpointDiffeomorph f₀ f₁ hb₀ hb₁ d₀ d₁ hd₀ hd₁ hr₀ hr₁ W hW K hK hZero hLe
local notation "h" => endpointHomeomorph f₀ f₁ hb₀ hb₁ d₀ d₁ hd₀ hd₁ hr₀ hr₁ W hW K hK hZero hLe

omit [CompactSpace S] in
/-- Every point of the entire source cut uses the SAME actual forward step. -/
theorem endpointDiffeomorph_apply (q : Sublevel f₀ d₀) :
    letI := nativeSublevelChartedSpace f₀ hb₀ d₀ hd₀ hr₀
    letI := nativeSublevelChartedSpace f₁ hb₁ d₁ hd₁ hr₁
    (e q:S) = (step W 0 1 (sublevelToInterior f₀ hb₀ d₀ hd₀ q):S) := rfl

omit [CompactSpace S] in
/-- Every point of the entire target cut uses the literal reverse SAME flow. -/
theorem endpointDiffeomorph_symm_apply (q : Sublevel f₁ d₁) :
    letI := nativeSublevelChartedSpace f₀ hb₀ d₀ hd₀ hr₀
    letI := nativeSublevelChartedSpace f₁ hb₁ d₁ hd₁ hr₁
    ((e).symm q:S) = (step W 1 0 (sublevelToInterior f₁ hb₁ d₁ hd₁ q):S) := rfl

omit [CompactSpace S] in
/-- The original-topology homeomorphism has the same whole forward map. -/
theorem endpointHomeomorph_apply (q : Sublevel f₀ d₀) :
    (h q:S) = (step W 0 1 (sublevelToInterior f₀ hb₀ d₀ hd₀ q):S) := rfl

omit [CompactSpace S] in
/-- The original-topology inverse has the same whole reverse map. -/
theorem endpointHomeomorph_symm_apply (q : Sublevel f₁ d₁) :
    ((h).symm q:S) = (step W 1 0 (sublevelToInterior f₁ hb₁ d₁ hd₁ q):S) := rfl
end EndpointEquations
end KnotHolonomy.Geometry.SurfaceParameterLevelTransport
