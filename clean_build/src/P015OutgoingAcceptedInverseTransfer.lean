import P015OutgoingAxisDiffeomorphWitness
import P015OutgoingRawTranslationRegular

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualSeifertCap SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceCapBoundaryRootData SourceCapNativeTubeDiffeomorph SourceActualCapNormalCharts
open SourceCapFilledChartedSpace SourceActualCapSphereCoordinates SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβb : β ≤ capAttachmentWidth x d)

/-- The literal full native cap inverse restricted to the SAME accepted interval. -/
def outgoingAcceptedProductInverse (a : outgoingShiftCapOpen x d n hn β hβb 0) :
    OutgoingProductCollar x d n :=
  (outgoingFullCapHomeomorph x d n hn).symm (outgoingShiftCapToFull x d n hn β hβb 0 a)

theorem outgoingAcceptedProductInverse_continuous :
    Continuous (outgoingAcceptedProductInverse x d n hn β hβb) :=
  (outgoingFullCapHomeomorph x d n hn).symm.continuous.comp (by
    unfold outgoingShiftCapToFull
    fun_prop)

theorem outgoingAcceptedProductInverse_time (a : outgoingShiftCapOpen x d n hn β hβb 0) :
    (outgoingAcceptedProductInverse x d n hn β hβb a).2.val ∈ Ioo 0 β := by
  rw [outgoingAcceptedProductInverse,← outgoingShiftCapHomeomorph_inverse_parameter]
  exact ((outgoingShiftCapHomeomorph x d n hn β hβb 0).symm a).2.property.1

theorem outgoingAcceptedProductInverse_cap (a : outgoingShiftCapOpen x d n hn β hβb 0) :
    (outgoingFullCapHomeomorph x d n hn (outgoingAcceptedProductInverse x d n hn β hβb a)).val = a.val :=
  congrArg Subtype.val ((outgoingFullCapHomeomorph x d n hn).apply_symm_apply _)

/-- A genuine local native inverse is propagated to the supplied point by a
fixed raw shift. The resulting map is exactly the original full cap inverse. -/
theorem outgoingAcceptedProductInverse_smoothAt_of_native
    (R : CapMetricRootData x d n) (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p)
    (W : Set (CollarNormalSource x d)) (hW : IsOpen W)
    (δ : ℝ) (hδ : δ ≤ capCollarWidth x d) (haδ : δ ≤ capAttachmentWidth x d)
    (hδpos : 0<δ) (hδβ : δ≤β)
    (hpath : ∀ v ∈ W, ∀ s : CapCollarTime x d, s.val < δ → ∀ t : unitInterval,
      (v,outgoingRootTimePath x d v.1.1 s t) ∈ outgoingRootValid x d n R p)
    (a : outgoingShiftCapOpen x d n hn β hβb 0)
    (ha : (outgoingAcceptedProductInverse x d n hn β hβb a).1 ∈
      outgoingNativeBoundaryOpen x d n hn R p a₀ W hW) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    (∀ c : ℝ, ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun z : outgoingShiftCapOpen x d n hn β hβb c =>
        (outgoingCapRawTranslation x d n hn β hβb c z).val)) →
    ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) OutgoingNativeProductModel ∞
      (outgoingAcceptedProductInverse x d n hn β hβb) a := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro hT
  let P := outgoingAcceptedProductInverse x d n hn β hβb
  let U := outgoingNativeBoundaryOpen x d n hn R p a₀ W hW
  let c : ℝ := δ/2-(P a).2.val
  let Ω : TopologicalSpace.Opens (outgoingShiftCapOpen x d n hn β hβb 0) :=
    ⟨{w | (P w).1∈U ∧ (P w).2.val+c∈Ioo 0 δ},
      (U.isOpen.preimage (outgoingAcceptedProductInverse_continuous x d n hn β hβb).fst).inter
        (isOpen_Ioo.preimage
          ((continuous_subtype_val.comp (outgoingAcceptedProductInverse_continuous x d n hn β hβb).snd).add
            continuous_const))⟩
  have haΩ : a∈Ω := by
    refine ⟨ha,?_,?_⟩ <;> dsimp only [c] <;> linarith
  let qT : Ω → OutgoingBoundary x d n × outgoingShiftTimeOpen β c := fun w =>
    ((P w.val).1,⟨(P w.val).2.val,
      outgoingAcceptedProductInverse_time x d n hn β hβb w.val,
      w.property.2.1,w.property.2.2.trans_le hδβ⟩)
  have hparam (w : Ω) : outgoingShiftParameter x d n β hβb c (qT w) = P w.val := by
    exact Prod.ext rfl (Subtype.ext rfl)
  have hcap (w : Ω) : outgoingShiftCapMap x d n hn β hβb c (qT w) = w.val.val := by
    unfold outgoingShiftCapMap
    rw [hparam]
    exact outgoingAcceptedProductInverse_cap x d n hn β hβb w.val
  let g : Ω → outgoingShiftCapOpen x d n hn β hβb c := fun w => ⟨w.val.val,⟨qT w,hcap w⟩⟩
  have hg : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ g := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingShiftCapOpen x d n hn β hβb c) _).mp
    change ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun w : Ω => w.val.val)
    exact (contMDiff_subtype_val (U := outgoingShiftCapOpen x d n hn β hβb 0)).comp
      (contMDiff_subtype_val (U := Ω))
  have hg_eq (w : Ω) : g w = outgoingShiftCapHomeomorph x d n hn β hβb c (qT w) :=
    Subtype.ext (hcap w).symm
  let qS : Ω → OutgoingNativeSmallSource x d n hn R p a₀ W hW δ := fun w =>
    (⟨(P w.val).1,w.property.1⟩,⟨(P w.val).2.val+c,w.property.2⟩)
  have hshift (w : Ω) : outgoingNativeSmallCapMap x d n hn R p a₀ W hW δ haδ (qS w) =
      (outgoingCapRawTranslation x d n hn β hβb c (g w)).val := by
    rw [hg_eq,outgoingCapRawTranslation_apply,outgoingShiftCapHomeomorph_apply]
    rfl
  let G : Ω → outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ := fun w =>
    ⟨(outgoingCapRawTranslation x d n hn β hβb c (g w)).val,⟨qS w,hshift w⟩⟩
  have hG : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ G := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingNativeSmallCapOpen x d n hn R p a₀ W hW δ haδ) _).mp
    exact (hT c).comp hg
  have he (w : Ω) : outgoingNativeSmallCapInverse x d n hn R p a₀ W hW δ hδ haδ hpath (G w) = qS w :=
    outgoingNativeSmallCapInverse_value x d n hn R p a₀ W hW δ hδ haδ hpath (G w) (qS w) (hshift w)
  have hqS : ContMDiff (modelWithCornersEuclideanHalfSpace 4) OutgoingNativeProductModel ∞ qS := by
    have hs := (outgoingNativeSmallCapInverse_smooth x d n hn R p a₀ W hW δ hδ haδ hpath).comp hG
    have heq : outgoingNativeSmallCapInverse x d n hn R p a₀ W hW δ hδ haδ hpath ∘ G = qS := funext he
    rwa [heq] at hs
  have hy : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (fun w : Ω => (P w.val).1) :=
    contMDiff_subtype_val.comp hqS.fst
  have htval : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (fun w : Ω => (P w.val).2.val) := by
    have hs := (contMDiff_subtype_val.comp hqS.snd).sub (contMDiff_const (c := c))
    have heq : (fun w : Ω => (qS w).2.val-c) = (fun w : Ω => (P w.val).2.val) := by
      funext w
      change (P w.val).2.val+c-c=(P w.val).2.val
      ring
    change ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (fun w : Ω => (qS w).2.val-c) at hs
    rwa [heq] at hs
  have ht : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
      (fun w : Ω => (P w.val).2) :=
    (ContMDiff.subtypeVal_comp_iff (capAttachmentTimeOpen x d) _).mp htval
  have hs : ContMDiff (modelWithCornersEuclideanHalfSpace 4) OutgoingNativeProductModel ∞
      (fun w : Ω => P w.val) := hy.prodMk ht
  exact (contMDiffAt_subtype_iff (x := (⟨a,haΩ⟩ : Ω))).mp (hs ⟨a,haΩ⟩)

/-- Both native sheets and the axis are retained at every time in the SAME
accepted interval. Its value is the original full cap inverse, without rescaling. -/
theorem outgoingAcceptedProductInverse_smooth_of_rawTranslations (hβ : 0<β) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    (∀ c : ℝ, ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun z : outgoingShiftCapOpen x d n hn β hβb c =>
        (outgoingCapRawTranslation x d n hn β hβb c z).val)) →
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) OutgoingNativeProductModel ∞
      (outgoingAcceptedProductInverse x d n hn β hβb) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro hT a
  by_cases hy : (outgoingAcceptedProductInverse x d n hn β hβb a).1.val.2 ∈ range d.representative
  · obtain ⟨R,p,a₀,W,hW,δ,hδ,haδ,hδpos,hδβ,hyU,hpath⟩ :=
      outgoingAxis_exists_native_diffeomorphism_data x d n hn
        (outgoingAcceptedProductInverse x d n hn β hβb a).1 hy β hβ
    exact outgoingAcceptedProductInverse_smoothAt_of_native x d n hn β hβb
      R p a₀ W hW δ hδ haδ hδpos hδβ hpath a hyU hT
  · let Ω : TopologicalSpace.Opens (outgoingShiftCapOpen x d n hn β hβb 0) :=
      ⟨{z | z.val ∈ outgoingRegularFilledCollarOpen x d n},
        (outgoingRegularFilledCollarOpen x d n).isOpen.preimage continuous_subtype_val⟩
    have haΩ : a∈Ω := by
      refine ⟨(outgoingShiftCapToFull x d n hn β hβb 0 a).property,?_⟩
      have hi := capInteriorCollar_inverse_divisor_iff x d
        (outgoingFullCollarPhysicalPoint x d n (outgoingShiftCapToFull x d n hn β hβb 0 a))
      have he := congrArg Prod.fst
        (outgoingFullCap_inverse_physical x d n hn (outgoingShiftCapToFull x d n hn β hβb 0 a))
      rw [he] at hi
      exact mt hi.mp hy
    let g : Ω → outgoingRegularFilledCollarOpen x d n := fun z => ⟨z.val.val,z.property⟩
    have hg : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞ g := by
      apply (ContMDiff.subtypeVal_comp_iff (outgoingRegularFilledCollarOpen x d n) _).mp
      change ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
        (fun w : Ω => w.val.val)
      exact (contMDiff_subtype_val (U := outgoingShiftCapOpen x d n hn β hβb 0)).comp
        (contMDiff_subtype_val (U := Ω))
    have hs := (outgoingRegularProductInverse_smooth x d n hn).comp hg
    have he : outgoingRegularProductInverse x d n hn ∘ g =
        fun z : Ω => outgoingAcceptedProductInverse x d n hn β hβb z.val := rfl
    rw [he] at hs
    exact (contMDiffAt_subtype_iff (x := (⟨a,haΩ⟩ : Ω))).mp (hs ⟨a,haΩ⟩)

#print axioms outgoingAcceptedProductInverse_smooth_of_rawTranslations

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
