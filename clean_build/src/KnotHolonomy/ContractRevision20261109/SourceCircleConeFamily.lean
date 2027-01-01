import KnotHolonomy.ContractRevision20261109.SourceCircleRadialCone

/-! Joint continuity of the SAME actual radial cone, including every
parameter at the centre. Its norm is exactly the source radial norm, so
no uniform regularity or embeddedness premise is introduced there. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261109.SourceCircleConeFamily
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open SourceContractiblePairBoundary SourcePuncturedComplexRadial SourceCircleRadialCone

variable {A : Type} [TopologicalSpace A]

def circleConeFamily (F : C(A × Circle,S3)) (q : A × ℂ) : E4 :=
  circleRadialCone (F.curry q.1) q.2

theorem circleConeFamily_norm (F : C(A × Circle,S3)) (q : A × ℂ) :
    ‖circleConeFamily F q‖=‖q.2‖ := circleRadialCone_norm _ _

theorem circleConeFamily_zero (F : C(A × Circle,S3)) (a : A) :
    circleConeFamily F (a,0)=0 := circleRadialCone_zero _

theorem circleConeFamily_continuousOn (F : C(A × Circle,S3)) :
    ContinuousOn (circleConeFamily F) {q:A × ℂ | q.2≠0} := by
  rw [continuousOn_iff_continuous_restrict]
  let j:C({q:A × ℂ | q.2≠0},complexPuncturedPair.snd):=
    ⟨fun q=>⟨q.val.2,q.property⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  have he:(fun q:{q:A × ℂ | q.2≠0}=>circleConeFamily F q.val)=
      fun q=>‖q.val.2‖•(F (q.val.1,puncturedRadial (j q)):E4):=by
    funext q
    exact circleRadialCone_nonzero _ _ q.property
  change Continuous (fun q:{q:A × ℂ | q.2≠0}=>circleConeFamily F q.val)
  rw [he]
  exact ((continuous_snd.comp continuous_subtype_val).norm).smul
    (continuous_subtype_val.comp (F.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (puncturedRadial.continuous.comp j.continuous))))

theorem circleConeFamily_continuous (F : C(A × Circle,S3)) : Continuous (circleConeFamily F) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hz:q.2=0
  · have he:circleConeFamily F q=0:=by
      change circleRadialCone _ q.2=0
      rw [hz,circleRadialCone_zero]
    change Tendsto (circleConeFamily F) (𝓝 q) (𝓝 (circleConeFamily F q))
    rw [he]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h:=((continuous_snd : Continuous (fun q:A × ℂ=>q.2)).norm).tendsto q
    simpa only [circleConeFamily_norm,hz,norm_zero] using h
  · exact (circleConeFamily_continuousOn F).continuousAt
      ((isClosed_eq continuous_snd continuous_const).isOpen_compl.mem_nhds hz)

def circleConeFamilyMap (F : C(A × Circle,S3)) : C(A × ℂ,E4) :=
  ⟨circleConeFamily F,circleConeFamily_continuous F⟩

theorem circleConeFamily_slice (F : C(A × Circle,S3)) (a : A) (z : ℂ) :
    circleConeFamilyMap F (a,z)=circleRadialCone (F.curry a) z := rfl

#print axioms circleConeFamily_continuous
end KnotHolonomy.ContractRevision20261109.SourceCircleConeFamily
