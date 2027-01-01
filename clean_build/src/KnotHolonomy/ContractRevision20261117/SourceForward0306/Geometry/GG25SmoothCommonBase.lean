import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SmoothNormalRightInverse
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk) (g₁ : P → Model 4)
  (o₁ : ∀ s,g₁ s∈OffAxisSource (G:=S.completion) n (S.atlas.charts p₁).chart)
  (e₁ : ∀ s,(coverPoint n (S.atlas.charts p₁).chart ⟨g₁ s,o₁ s⟩).val ∈ actualEndOpen S.completion true)
local notation "Q" => actualNativeEndPoint x d S p₁ g₁ o₁ e₁
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p₂).chart

theorem exists_smoothActualCommonBase_nativeRepresentative (hn : 0<n) (t : P)
    (hg : ContDiffAt ℝ ∞ g₁ t)
    (z₂ : Model 4) (ho : z₂∈OffAxisSource (G:=S.completion) n C)
    (hq : uniformizingMap S.completion n C z₂ = (Q t).val.val) :
    ∃ (g₂ : P → Model 4) (o₂ : ∀ s,g₂ s∈OffAxisSource (G:=S.completion) n C)
      (e₂ : ∀ s,(coverPoint n C ⟨g₂ s,o₂ s⟩).val ∈ actualEndOpen S.completion true),
      g₂ t=z₂ ∧ ContDiffAt ℝ ∞ g₂ t ∧ Q =ᶠ[𝓝 t] actualNativeEndPoint x d S p₂ g₂ o₂ e₂ := by

  classical
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let Y := fun s => (C).chart.symm (Q s).val.val
  have ht : (Q t).val.val∈(C).chart.target := by rw [←hq]; exact (C).chart.map_source ho.1
  have hchart := (C).smooth_inverse.contMDiffAt ((C).chart.open_target.mem_nhds ht)
  have hbase : ContMDiffAt 𝓘(ℝ,P) (𝓡 4) ∞ (fun s => (Q s).val) t := by
    let q₀ := (Q t).val
    have h := (coverBaseExtension_smoothAt S p₁ q₀ ⟨g₁ t,o₁ t⟩).comp t hg.contMDiffAt
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun s => (coverBaseExtension_apply S p₁ q₀ ⟨g₁ s,o₁ s⟩).symm)
  have hamb := (actualComplement_inclusion_contMDiff S.completion (Q t).val).comp t hbase
  have hy : ContDiffAt ℝ ∞ Y t := contMDiffAt_iff_contDiffAt.mp (hchart.comp t hamb)
  have hyt : Y t=normalUniformizingCoordinates n z₂ := by
    dsimp only [Y]; rw [←hq]; exact (C).chart.left_inv ho.1
  have hnz := ((GG13.actualOffAxisSource_eq S.completion n C) ▸ ho).2
  obtain ⟨g,hgt,hgs,H⟩ := exists_smoothNativeParameterLift n hn z₂ hnz Y t hy hyt
  have htarget : ∀ᶠ s in 𝓝 t, (Q s).val.val∈(C).chart.target :=
    hamb.continuousAt.preimage_mem_nhds ((C).chart.open_target.mem_nhds ht)
  let Good := fun s => g s∈OffAxisSource (G:=S.completion) n C ∧
    uniformizingMap S.completion n C (g s)=(Q s).val.val
  have hgood : ∀ᶠ s in 𝓝 t, Good s := by
    filter_upwards [H,htarget] with s hs hT
    have hsrc : normalUniformizingCoordinates n (g s)∈(C).chart.source := by
      rw [hs]; exact (C).chart.map_target hT
    have hread : uniformizingMap S.completion n C (g s)=(Q s).val.val := by
      change (C).chart (normalUniformizingCoordinates n (g s))=_
      rw [hs]; exact (C).chart.right_inv hT
    refine ⟨⟨hsrc,?_⟩,hread⟩
    rw [hread]; exact (Q s).val.property
  let g₂ := fun s => if Good s then g s else z₂
  have heq : g₂ =ᶠ[𝓝 t] g := hgood.mono (fun s hs => if_pos hs)
  have ho₂ (s : P) : g₂ s∈OffAxisSource (G:=S.completion) n C := by
    by_cases hs : Good s
    · simpa [g₂,hs] using hs.1
    · simpa [g₂,hs] using ho
  have he₂ (s : P) : (coverPoint n C ⟨g₂ s,ho₂ s⟩).val ∈ actualEndOpen S.completion true := by
    change uniformizingMap S.completion n C (g₂ s)∈_
    by_cases hs : Good s
    · rw [show g₂ s=g s by simp [g₂,hs],hs.2]; exact (Q s).property
    · rw [show g₂ s=z₂ by simp [g₂,hs],hq]; exact (Q t).property
  refine ⟨g₂,ho₂,he₂,heq.eq_of_nhds.trans hgt,hgs.congr_of_eventuallyEq heq,?_⟩
  filter_upwards [hgood,heq] with s hs he
  apply Subtype.ext
  apply Subtype.ext
  change (Q s).val.val=uniformizingMap S.completion n C (g₂ s)
  rw [he]; exact hs.2.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_smoothActualCommonBase_nativeRepresentative
