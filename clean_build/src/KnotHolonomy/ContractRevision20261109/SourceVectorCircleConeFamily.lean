import KnotHolonomy.ContractRevision20261109.SourceCircleConeFamily

/-! Literal radial cones with a continuous vector-valued boundary family.
A compact parameter space supplies its bound internally. This is used for
positive rescaling of the SAME original affine/spherical cone maps. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Filter Metric
namespace KnotHolonomy.ContractRevision20261109.SourceVectorCircleConeFamily
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open SourceContractiblePairBoundary SourcePuncturedComplexRadial SourceCircleRadialCone

variable {A : Type} [TopologicalSpace A]

def vectorCircleConeFamily (F : C(A × Circle,E4)) (q : A × ℂ) : E4 := by
  classical
  exact if h:q.2=0 then 0 else ‖q.2‖•F (q.1,puncturedRadial ⟨q.2,h⟩)

theorem vectorCircleConeFamily_zero (F : C(A × Circle,E4)) (a : A) :
    vectorCircleConeFamily F (a,0)=0 := dif_pos rfl

theorem vectorCircleConeFamily_nonzero (F : C(A × Circle,E4)) (q : A × ℂ) (hz:q.2≠0) :
    vectorCircleConeFamily F q=‖q.2‖•F (q.1,puncturedRadial ⟨q.2,hz⟩) := dif_neg hz

theorem vectorCircleConeFamily_norm_le (F : C(A × Circle,E4)) (C : ℝ)
    (hC : ∀q,‖F q‖≤C) (q : A × ℂ) : ‖vectorCircleConeFamily F q‖≤C*‖q.2‖ := by
  by_cases hz:q.2=0
  · simp only [vectorCircleConeFamily,hz,dif_pos,norm_zero,mul_zero,le_refl]
  · rw [vectorCircleConeFamily_nonzero F q hz,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem vectorCircleConeFamily_continuousOn (F : C(A × Circle,E4)) :
    ContinuousOn (vectorCircleConeFamily F) {q:A × ℂ|q.2≠0} := by
  rw [continuousOn_iff_continuous_restrict]
  let j:C({q:A × ℂ|q.2≠0},complexPuncturedPair.snd):=
    ⟨fun q=>⟨q.val.2,q.property⟩,(continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  have he:(fun q:{q:A × ℂ|q.2≠0}=>vectorCircleConeFamily F q.val)=
      fun q=>‖q.val.2‖•F (q.val.1,puncturedRadial (j q)):=by
    funext q
    exact vectorCircleConeFamily_nonzero F q.val q.property
  change Continuous (fun q:{q:A × ℂ|q.2≠0}=>vectorCircleConeFamily F q.val)
  rw [he]
  exact ((continuous_snd.comp continuous_subtype_val).norm).smul
    (F.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (puncturedRadial.continuous.comp j.continuous)))

theorem vectorCircleConeFamily_continuous_of_bound (F : C(A × Circle,E4))
    (C : ℝ) (hC : ∀q,‖F q‖≤C) : Continuous (vectorCircleConeFamily F) := by
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hz:q.2=0
  · have he:vectorCircleConeFamily F q=0:=by
      change (if h:q.2=0 then 0 else ‖q.2‖•F (q.1,puncturedRadial ⟨q.2,h⟩))=0
      exact dif_pos hz
    change Tendsto (vectorCircleConeFamily F) (𝓝 q) (𝓝 (vectorCircleConeFamily F q))
    rw [he]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hc:Continuous (fun r:A × ℂ=>C*‖r.2‖):=
      (continuous_const : Continuous (fun _:A × ℂ=>C)).mul continuous_snd.norm
    have ht:Tendsto (fun r:A × ℂ=>C*‖r.2‖) (𝓝 q) (𝓝 0):=by
      simpa only [hz,norm_zero,mul_zero] using hc.tendsto q
    exact squeeze_zero (fun r=>norm_nonneg _) (vectorCircleConeFamily_norm_le F C hC) ht
  · exact (vectorCircleConeFamily_continuousOn F).continuousAt
      ((isClosed_eq continuous_snd continuous_const).isOpen_compl.mem_nhds hz)

variable [CompactSpace A] [Nonempty A]

theorem vectorCircleConeFamily_exists_bound (F : C(A × Circle,E4)) : ∃C:ℝ,∀q,‖F q‖≤C := by
  obtain ⟨p,hp,hmax⟩:=(isCompact_univ : IsCompact (univ:Set (A × Circle))).exists_isMaxOn
    Set.univ_nonempty F.continuous.norm.continuousOn
  exact ⟨‖F p‖,fun q=>hmax (mem_univ q)⟩

theorem vectorCircleConeFamily_continuous (F : C(A × Circle,E4)) :
    Continuous (vectorCircleConeFamily F) := by
  obtain ⟨C,hC⟩:=vectorCircleConeFamily_exists_bound F
  exact vectorCircleConeFamily_continuous_of_bound F C hC

def vectorCircleConeFamilyMap (F : C(A × Circle,E4)) : C(A × ℂ,E4) :=
  ⟨vectorCircleConeFamily F,vectorCircleConeFamily_continuous F⟩

#print axioms vectorCircleConeFamily_continuous
end KnotHolonomy.ContractRevision20261109.SourceVectorCircleConeFamily
