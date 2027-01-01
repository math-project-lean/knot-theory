import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25DistinctChartReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualProductCoverJacobian
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u

theorem positiveNativeUniformizing_onto (n : ℕ) (hn : 0<n) :
    Surjective (normalUniformizingCoordinates n) := by
  intro y
  let z := normalProjection y
  obtain ⟨v,hv⟩ : ∃ v,coverMap n v=z := by
    by_cases hz : z=0
    · exact ⟨0,by simp [coverMap,hz]⟩
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    refine ⟨polarPoint (‖z‖,(normalComplexCLM z).arg/(n:ℝ)),?_⟩
    rw [coverMap_polarPoint n (norm_pos_iff.mpr hz)]
    change polarPoint (‖z‖,(n:ℝ)*((normalComplexCLM z).arg/(n:ℝ)))=z
    rw [show (n:ℝ)*((normalComplexCLM z).arg/(n:ℝ)) = (normalComplexCLM z).arg by field_simp]
    exact polarPoint_norm_arg z
  refine ⟨y-normalInclusion z+normalInclusion v,?_⟩
  simp only [normalUniformizingCoordinates,map_add,map_sub,original_normalProjection_inclusion,
    original_tangentialProjection_normalInclusion,sub_zero,add_zero]
  change tangentialProjection y + normalInclusion (coverMap n (z-z+v))=y
  rw [sub_self,zero_add,hv]
  exact original_native_decomposition y

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk) (g₁ : P → Model 4)
  (o₁ : ∀ s,g₁ s∈OffAxisSource (G:=S.completion) n (S.atlas.charts p₁).chart)
  (e₁ : ∀ s,(coverPoint n (S.atlas.charts p₁).chart ⟨g₁ s,o₁ s⟩).val ∈ actualEndOpen S.completion true)
local notation "Q" => actualNativeEndPoint x d S p₁ g₁ o₁ e₁
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p₂).chart

theorem exists_actualCommonBase_nativeRepresentative (hn : 0<n) (t : P)
    (hg : ContDiffAt ℝ ∞ g₁ t)
    (z₂ : Model 4) (ho : z₂∈OffAxisSource (G:=S.completion) n C)
    (hq : uniformizingMap S.completion n C z₂ = (Q t).val.val) :
    ∃ (g₂ : P → Model 4) (o₂ : ∀ s,g₂ s∈OffAxisSource (G:=S.completion) n C)
      (e₂ : ∀ s,(coverPoint n C ⟨g₂ s,o₂ s⟩).val ∈ actualEndOpen S.completion true),
      g₂ t=z₂ ∧ Q =ᶠ[𝓝 t] actualNativeEndPoint x d S p₂ g₂ o₂ e₂ := by
  classical
  let pick (s : P) := Classical.choose (positiveNativeUniformizing_onto n hn ((C).chart.symm (Q s).val.val))
  have hp (s : P) : normalUniformizingCoordinates n (pick s)=(C).chart.symm (Q s).val.val :=
    Classical.choose_spec (positiveNativeUniformizing_onto n hn _)
  let U := {s : P | (Q s).val.val ∈ (C).chart.target}
  have ht : t∈U := by rw [Set.mem_setOf_eq,←hq]; exact (C).chart.map_source ho.1
  have hu : U ∈ 𝓝 t :=
    ((continuous_subtype_val.continuousAt.comp continuous_subtype_val.continuousAt).comp
      (actualNativeEndPoint_continuousAt x d S p₁ g₁ o₁ e₁ t hg)).preimage_mem_nhds
        ((C).chart.open_target.mem_nhds ht)
  let g (s : P) := if s=t then z₂ else if s∈U then pick s else z₂
  have hread (s : P) (hs : s∈U) : uniformizingMap S.completion n C (g s)=(Q s).val.val := by
    by_cases h : s=t
    · subst s; simpa [g] using hq
    · simp only [g,if_neg h,if_pos hs]
      change (C).chart (normalUniformizingCoordinates n (pick s))=_
      rw [hp]; exact (C).chart.right_inv hs
  have hgo (s : P) : g s∈OffAxisSource (G:=S.completion) n C := by
    by_cases h : s=t
    · simpa [g,h] using ho
    by_cases hs : s∈U
    · refine ⟨?_,?_⟩
      · change normalUniformizingCoordinates n (g s) ∈ (C).chart.source
        rw [show g s=pick s by simp [g,h,hs],hp]; exact (C).chart.map_target hs
      · rw [hread s hs]; exact (Q s).val.property
    · simpa [g,h,hs] using ho
  have hge (s : P) : (coverPoint n C ⟨g s,hgo s⟩).val ∈ actualEndOpen S.completion true := by
    change uniformizingMap S.completion n C (g s) ∈ _
    by_cases hs : s∈U
    · rw [hread s hs]; exact (Q s).property
    · have h : s≠t := fun he => hs (he ▸ ht)
      rw [show g s=z₂ by simp [g,h,hs],hq]; exact (Q t).property
  refine ⟨g,hgo,hge,by simp [g],?_⟩
  filter_upwards [hu] with s hs
  exact Subtype.ext (Subtype.ext (hread s hs).symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_actualCommonBase_nativeRepresentative
