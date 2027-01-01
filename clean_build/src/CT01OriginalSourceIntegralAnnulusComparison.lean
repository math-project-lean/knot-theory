import CT01OriginalSourceIntegralAnnulusStrip
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory AlgebraicTopology Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralAnnulusComparison
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus
open CT01OutgoingSameSeamSupportedChain CT01OriginalSourceIntegralAnnulusStrip

variable {K : Representative} (d : ImmersedDisk K)
local notation "M" => PuncturedSource d

def sourceAnnulusAngle : C(M,Circle) :=
  ⟨fun p => (actualSourceAnnulusHomeomorph d p).1,
    continuous_fst.comp (actualSourceAnnulusHomeomorph d).continuous⟩

private theorem angle_slice (s : unitInterval) :
    (sourceAnnulusAngle d).comp (sourceAnnulusSlice d s) = ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro θ
  change ((actualSourceAnnulusHomeomorph d) ((actualSourceAnnulusHomeomorph d).symm (θ,s))).1 = θ
  rw [Homeomorph.apply_symm_apply]

private def scaleClock (p : unitInterval × unitInterval) : unitInterval :=
  ⟨(1-p.1.val)*p.2.val, mul_nonneg (sub_nonneg.mpr p.1.property.2) p.2.property.1,
    (mul_le_mul_of_nonneg_left p.2.property.2 (sub_nonneg.mpr p.1.property.2)).trans
      (by rw [mul_one]; exact sub_le_self _ p.1.property.1)⟩

private theorem scaleClock_continuous : Continuous scaleClock :=
  (((continuous_const : Continuous (fun _ : unitInterval × unitInterval => (1:ℝ))).sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def innerContraction : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.id M))
    (TopCat.ofHom ((sourceAnnulusSlice d 0).comp (sourceAnnulusAngle d))) :=
  { toContinuousMap := ⟨fun q => (actualSourceAnnulusHomeomorph d).symm
      ((actualSourceAnnulusHomeomorph d q.2).1,scaleClock (q.1,(actualSourceAnnulusHomeomorph d q.2).2)),
      (actualSourceAnnulusHomeomorph d).symm.continuous.comp
        ((continuous_fst.comp ((actualSourceAnnulusHomeomorph d).continuous.comp continuous_snd)).prodMk
          (scaleClock_continuous.comp (continuous_fst.prodMk
            (continuous_snd.comp ((actualSourceAnnulusHomeomorph d).continuous.comp continuous_snd)))))⟩
    map_zero_left := fun p => by
      change (actualSourceAnnulusHomeomorph d).symm
        ((actualSourceAnnulusHomeomorph d p).1,scaleClock (0,(actualSourceAnnulusHomeomorph d p).2)) = p
      rw [show scaleClock (0,(actualSourceAnnulusHomeomorph d p).2) =
        (actualSourceAnnulusHomeomorph d p).2 from Subtype.ext (by simp [scaleClock])]
      exact (actualSourceAnnulusHomeomorph d).symm_apply_apply p
    map_one_left := fun p => by
      change (actualSourceAnnulusHomeomorph d).symm
        ((actualSourceAnnulusHomeomorph d p).1,scaleClock (1,(actualSourceAnnulusHomeomorph d p).2)) =
          (actualSourceAnnulusHomeomorph d).symm ((actualSourceAnnulusHomeomorph d p).1,0)
      rw [show scaleClock (1,(actualSourceAnnulusHomeomorph d p).2) = 0 from
        Subtype.ext (by simp [scaleClock])] }

private theorem push_comp {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
    (f : C(A,B)) (g : C(B,Z)) (n : ℕ) (v : (chains A).X n) :
    (push (g.comp f)).f n v = (push g).f n ((push f).f n v) :=
  ConcreteCategory.congr_hom
    (congrArg (fun k => k.f n) (integralFunctor.map_comp (TopCat.ofHom f) (TopCat.ofHom g))) v

private theorem bd_push {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A,B)) (n : ℕ) (v : (chains A).X (n+1)) :
    (chains B).d (n+1) n ((push f).f (n+1) v) =
      (push f).f n ((chains A).d (n+1) n v) :=
  ConcreteCategory.congr_hom ((push f).comm (n+1) n) v

/-- Same integral local class for the original z and the literal swept outgoing
angular cycle. The error is an explicit boundary plus an exact inner end chain.
No injectivity/excision theorem or normalization sign is assumed here. -/
theorem original_source_cycle_compare_integral_strip
    (z : (chains M).X 2) (a b : (chains Circle).X 1)
    (hb : (chains Circle).d 1 0 b = 0)
    (hz : (chains M).d 2 1 z =
      (push (sourceAnnulusSlice d 0)).f 1 a + (push (sourceAnnulusSlice d 1)).f 1 b) :
    ∃ W : (chains M).X 3, ∃ v : (chains Circle).X 2,
      z - originalIntegralAnnulusStrip d b =
        (chains M).d 3 2 W + (push (sourceAnnulusSlice d 0)).f 2 v := by
  let j := sourceAnnulusSlice d 0
  let r := sourceAnnulusAngle d
  let e := j.comp r
  let E := push e
  let w := z - originalIntegralAnnulusStrip d b
  have he : e.comp j = j := by
    dsimp only [e,r,j]; rw [ContinuousMap.comp_assoc,angle_slice,ContinuousMap.comp_id]
  have ee : e.comp e = e := by
    change e.comp (j.comp r) = j.comp r
    rw [←ContinuousMap.comp_assoc,he]
  have dw : (chains M).d 2 1 w = (push j).f 1 (a+b) := by
    change ((chains M).d 2 1).hom (z - originalIntegralAnnulusStrip d b) = _
    rw [map_sub]
    change (chains M).d 2 1 z - (chains M).d 2 1 (originalIntegralAnnulusStrip d b) =
      ((push j).f 1).hom (a+b)
    rw [hz,originalIntegralAnnulusStrip_boundary d b hb,map_add]
    change _ = (push j).f 1 a + (push j).f 1 b
    abel
  let u := w - E.f 2 w
  have du : (chains M).d 2 1 u = 0 := by
    change ((chains M).d 2 1).hom (w-E.f 2 w) = 0
    rw [map_sub]
    change (chains M).d 2 1 w - (chains M).d 2 1 ((push e).f 2 w) = 0
    rw [bd_push,dw,←push_comp,he,sub_self]
  have eu : E.f 2 u = 0 := by
    change (E.f 2).hom (w-E.f 2 w) = 0
    rw [map_sub]
    change (push e).f 2 w - (push e).f 2 ((push e).f 2 w) = 0
    rw [←push_comp,ee,sub_self]
  let L := (innerContraction d).singularChainComplexFunctorObjMap (ModuleCat.of ℤ (ULift.{0} ℤ))
  have h := L.comm 2
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl),
      prevD_eq _ (show (ComplexShape.down ℕ).Rel 3 2 from rfl)] at h
  have hh := ConcreteCategory.congr_hom h u
  change (push (ContinuousMap.id M)).f 2 u =
      (L.hom 1 2) ((chains M).d 2 1 u) + (chains M).d 3 2 ((L.hom 2 3) u) + E.f 2 u at hh
  have hi : push (ContinuousMap.id M) = 𝟙 (chains M) := integralFunctor.map_id _
  rw [hi,du,eu] at hh
  have dL : (chains M).d 3 2 ((L.hom 2 3) u) = u := by
    simpa using hh.symm
  refine ⟨(L.hom 2 3) u,(push r).f 2 w,?_⟩
  rw [dL,←push_comp]
  change w = (w-E.f 2 w) + E.f 2 w
  abel

#print axioms original_source_cycle_compare_integral_strip
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralAnnulusComparison
