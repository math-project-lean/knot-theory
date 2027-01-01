import KnotHolonomy.ContractRevision20261125.P003.BoundaryMetricOverlap

/-! Full-axis metric covariance follows from the exact original punctured
metric pullbacks and continuity. The dense punctured set is used only in the
proof; the metric and the atlas retain the axis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryMetricCovariance
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis ReferenceConnection GaugeGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open BoundaryI01Atlas BoundaryMetricOverlap
abbrev E3 := BoundaryI01Atlas.E3

def tensor (K : Representative) (n : ℕ) : BoundaryChart K → E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ
  | .inl s => BoundaryFullChartMetric.tensor K s
  | .inr p => BoundaryOriginalMetric.tensor K (n : ℝ) p

def InnerAt (K : Representative) : BoundaryChart K → E3 → Prop
  | .inl s, x => ‖((fullChart s).symm x).2‖ ≤ innerRadius K
  | .inr _, _ => True

def offAxis (K : Representative) : BoundaryChart K → Set E3
  | .inl _ => {x | (splitModel x).2 ≠ 0}
  | .inr _ => univ

theorem offAxis_dense (K : Representative) (i : BoundaryChart K) : Dense (offAxis K i) := by
  cases i with
  | inl s =>
    exact (dense_compl_singleton (0 : E2)).preimage
      (isOpenMap_snd.comp splitModel.toHomeomorph.isOpenMap)
  | inr p => exact dense_univ

theorem offAxis_physical (K : Representative) (n : ℕ) (i : BoundaryChart K)
    {x : E3} (hx : x ∈ chartDomain K i) (ho : x ∈ offAxis K i) :
    chartProjection K n i x ∉ range K := by
  cases i with
  | inl s =>
    exact (nativeTubeCoveredParam K n ⟨(fullChart s).symm x,hx.2,ho⟩).property
  | inr p => exact ((regularChart K p).symm x).property

theorem tensor_smooth (K : Representative) (n : ℕ) (i : BoundaryChart K) :
    ContDiffOn ℝ ∞ (tensor K n i) (chartDomain K i) := by
  cases i with
  | inl s => exact (BoundaryFullChartMetric.tensor_smooth K s).mono inter_subset_left
  | inr p => exact BoundaryOriginalMetric.tensor_smooth K (n : ℝ) p

def toRegular (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (i : BoundaryChart K) (q : Complement K) : ActualArrow K n :=
  match i with
  | .inl s => fullRegularArrow K n hn s q
  | .inr p => regularRegularArrow K n p q

@[simp] theorem toRegular_source (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (i : BoundaryChart K) (q : Complement K) : (toRegular K n hn i q).source = i := by
  cases i <;> rfl
@[simp] theorem toRegular_target (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (i : BoundaryChart K) (q : Complement K) : (toRegular K n hn i q).target = .inr q := by
  cases i <;> rfl

theorem toRegular_mem (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (i : BoundaryChart K) (q : Complement K) (x : E3)
    (hx : x ∈ chartDomain K i) (he : chartProjection K n i x = q.val) :
    x ∈ (toRegular K n hn i q).domain := by
  obtain ⟨y,hy,hp⟩ := regular_covered K q
  cases i with
  | inl s => exact (fullRegular_lift K n hn s q x y hx hy (he.trans hp.symm)).1
  | inr p => exact (regularRegular_lift K n p q x y hx hy (he.trans hp.symm)).1

theorem toRegular_metric (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (i : BoundaryChart K) (q : Complement K) (x : E3)
    (hx : x ∈ (toRegular K n hn i q).domain) (hr : InnerAt K i x) (v w : E3) :
    BoundaryOriginalMetric.tensor K (n : ℝ) q ((toRegular K n hn i q).toFun x)
      (arrowDerivative (toRegular K n hn i q) x v)
      (arrowDerivative (toRegular K n hn i q) x w) = tensor K n i x v w := by
  cases i with
  | inl s => exact mixed_metric K hn s q x hx hr v w
  | inr p => exact regular_metric (n : ℝ) (regularRegularArrow K n p q) p q rfl rfl hx v w

theorem derivative_toRegular (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (a : ActualArrow K n) (q : Complement K) (x : E3)
    (hx : x ∈ a.domain)
    (hb : x ∈ (toRegular K n hn a.source q).domain)
    (hc : a.toFun x ∈ (toRegular K n hn a.target q).domain) :
    ((arrowDerivative (toRegular K n hn a.target q) (a.toFun x)).toContinuousLinearMap).comp
      (arrowDerivative a x).toContinuousLinearMap =
    (arrowDerivative (toRegular K n hn a.source q) x).toContinuousLinearMap := by
  let b := toRegular K n hn a.source q
  let c := toRegular K n hn a.target q
  have hA := (a.domain_open).mem_nhds hx
  have hB := b.domain_open.mem_nhds hb
  have hC := ((a.localDiffeomorph x hx).contMDiffAt.contDiffAt.continuousAt).preimage_mem_nhds
    (c.domain_open.mem_nhds hc)
  have he : (fun z => c.toFun (a.toFun z)) =ᶠ[𝓝 x] b.toFun := by
    filter_upwards [hA,hB,hC] with z hz hzb hzc
    apply (regularChart K q).symm.injOn
    · change c.toFun (a.toFun z) ∈ (regularChart K q).target
      simpa only [c,toRegular_target,chartDomain] using c.mapsTo hzc
    · change b.toFun z ∈ (regularChart K q).target
      simpa only [b,toRegular_target,chartDomain] using b.mapsTo hzb
    apply Subtype.ext
    have h1 := c.projection (a.toFun z) hzc
    have h2 := b.projection z hzb
    simp only [c,b,toRegular_source,toRegular_target,chartProjection] at h1 h2
    exact h1.trans ((a.projection z hz).trans h2.symm)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (c.toFun ∘ a.toFun) x = fderiv ℝ b.toFun x at hd
  rw [fderiv_comp x ((c.localDiffeomorph (a.toFun x) hc).contMDiffAt.contDiffAt.differentiableAt
      (by simp)) ((a.localDiffeomorph x hx).contMDiffAt.contDiffAt.differentiableAt (by simp))] at hd
  have da := arrowDerivative_eq a x hx
  have db := arrowDerivative_eq b x hb
  have dc := arrowDerivative_eq c (a.toFun x) hc
  rw [fderivWithin_of_isOpen a.domain_open hx] at da
  rw [fderivWithin_of_isOpen b.domain_open hb] at db
  rw [fderivWithin_of_isOpen c.domain_open hc] at dc
  simpa only [← da, ← db, ← dc] using hd

theorem covariance_offAxis (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (a : ActualArrow K n) (x : E3) (hx : x ∈ a.domain)
    (ho : x ∈ offAxis K a.source)
    (hr : InnerAt K a.source x) (hs : InnerAt K a.target (a.toFun x)) (v w : E3) :
    tensor K n a.target (a.toFun x) (arrowDerivative a x v) (arrowDerivative a x w) =
    tensor K n a.source x v w := by
  let q : Complement K := ⟨chartProjection K n a.source x,
    offAxis_physical K n a.source (a.domain_subset hx) ho⟩
  let b := toRegular K n hn a.source q
  let c := toRegular K n hn a.target q
  have hb : x ∈ b.domain := toRegular_mem K n hn a.source q x (a.domain_subset hx) rfl
  have hc : a.toFun x ∈ c.domain :=
    toRegular_mem K n hn a.target q (a.toFun x) (a.mapsTo hx) (a.projection x hx)
  have he : c.toFun (a.toFun x) = b.toFun x := by
    apply (regularChart K q).symm.injOn
    · change c.toFun (a.toFun x) ∈ (regularChart K q).target
      simpa only [c,toRegular_target,chartDomain] using c.mapsTo hc
    · change b.toFun x ∈ (regularChart K q).target
      simpa only [b,toRegular_target,chartDomain] using b.mapsTo hb
    apply Subtype.ext
    have h1 := c.projection (a.toFun x) hc
    have h2 := b.projection x hb
    simp only [c,b,toRegular_source,toRegular_target,chartProjection] at h1 h2
    exact h1.trans ((a.projection x hx).trans h2.symm)
  have hd := derivative_toRegular K n hn a q x hx hb hc
  have hdv := congrArg (fun L : E3 →L[ℝ] E3 => L v) hd
  have hdw := congrArg (fun L : E3 →L[ℝ] E3 => L w) hd
  rw [← toRegular_metric K n hn a.target q (a.toFun x) hc hs,
    ← toRegular_metric K n hn a.source q x hb hr]
  change BoundaryOriginalMetric.tensor K (n : ℝ) q (c.toFun (a.toFun x))
    (arrowDerivative c (a.toFun x) (arrowDerivative a x v))
    (arrowDerivative c (a.toFun x) (arrowDerivative a x w)) = _
  change arrowDerivative c (a.toFun x) (arrowDerivative a x v) = arrowDerivative b x v at hdv
  change arrowDerivative c (a.toFun x) (arrowDerivative a x w) = arrowDerivative b x w at hdw
  rw [he,hdv,hdw]

theorem arrowDerivative_smooth {K : Representative} {n : ℕ} (a : ActualArrow K n) :
    ContDiffOn ℝ ∞ (fun x => (arrowDerivative a x).toContinuousLinearMap) a.domain := by
  apply ((arrow_contDiffOn a).fderiv_of_isOpen a.domain_open (by simp)).congr
  intro x hx
  rw [arrowDerivative_eq a x hx,fderivWithin_of_isOpen a.domain_open hx]

theorem covariance (K : Representative) (n : ℕ) (hn : n ≠ 0)
    (a : ActualArrow K n)
    (hr : ∀ x ∈ a.domain, InnerAt K a.source x ∧ InnerAt K a.target (a.toFun x))
    (x : E3) (hx : x ∈ a.domain) (v w : E3) :
    tensor K n a.target (a.toFun x) (arrowDerivative a x v) (arrowDerivative a x w) =
    tensor K n a.source x v w := by
  have ht := (tensor_smooth K n a.target).comp (arrow_contDiffOn a) a.mapsTo
  have hd := arrowDerivative_smooth a
  have hl := (ht.clm_apply (hd.clm_apply (contDiffOn_const (c := v)))).clm_apply
    (hd.clm_apply (contDiffOn_const (c := w)))
  have hs := (((tensor_smooth K n a.source).mono a.domain_subset).clm_apply
    (contDiffOn_const (c := v))).clm_apply (contDiffOn_const (c := w))
  have he : EqOn
      (fun y => tensor K n a.target (a.toFun y) (arrowDerivative a y v) (arrowDerivative a y w))
      (fun y => tensor K n a.source y v w) (a.domain ∩ offAxis K a.source) := by
    intro y hy
    exact covariance_offAxis K n hn a y hy.1 hy.2 (hr y hy.1).1 (hr y hy.1).2 v w
  exact (he.of_subset_closure hl.continuousOn hs.continuousOn inter_subset_left
    ((offAxis_dense K a.source).open_subset_closure_inter a.domain_open)) hx

#print axioms covariance_offAxis
#print axioms covariance
end KnotHolonomy.ContractRevision20261125.P003.BoundaryMetricCovariance
