import P043NativeScalarPlateauBounds

/-! A compact boundary and two actual constant time plateaux give global
all-order intrinsic scalar bounds on the complete product cylinder. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 160000
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarJets
universe u
variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  (A : NativeAtlasData (Y×ℝ)) (L : NativeAtlasLaws A) (g : NativeMetricData A)

include L in
theorem product_plateau_covariant_jets (rho : Y×ℝ→ℝ)
    (hrho : ∀i,ContDiffOn ℝ ∞ (fun z=>rho (A.projection i z)) (A.domain i))
    (lo hi cLo cHi : ℝ)
    (hLo : ∀p : Y×ℝ,p.2≤lo→ rho p=cLo)
    (hHi : ∀p : Y×ℝ,hi≤p.2→ rho p=cHi) (m : ℕ) :
    ∃B : ℝ,0≤B ∧ ∀k≤m,∀i z,z∈A.domain i→
      P043NativeTensorAlgebra.coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z)
        (field A g rho k i z)≤B := by
  let K : Set (Y×ℝ) := univ×ˢIcc lo hi
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  let C := max |cLo| |cHi|
  have hC : 0≤C := (abs_nonneg cLo).trans (le_max_left _ _)
  apply compact_transition_covariant_jets A L g rho hrho K hK C hC ?_ m
  intro p hp
  by_cases hlo : p.2<lo
  · refine ⟨cLo,le_max_left _ _,?_⟩
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlo] with q hq
    exact hLo q hq.le
  · have hhi : hi<p.2 := by
      by_contra h
      exact hp ⟨mem_univ _,le_of_not_gt hlo,le_of_not_gt h⟩
    refine ⟨cHi,le_max_right _ _,?_⟩
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hhi] with q hq
    exact hHi q hq.le

#print axioms product_plateau_covariant_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeScalarJets
