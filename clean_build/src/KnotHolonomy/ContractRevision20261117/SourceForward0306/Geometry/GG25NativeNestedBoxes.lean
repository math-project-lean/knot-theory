import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualReturnIdentity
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


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
abbrev axisBox (a : axisPlane) (R : ℝ) := Metric.ball a R × fullDisk R
def boxCenter (a : axisPlane) {R : ℝ} (hr : 0<R) : axisBox a R :=
  (⟨a,Metric.mem_ball_self hr⟩,⟨0,by simpa using hr⟩)
def boxPost {a : axisPlane} {R : ℝ} (q : axisBox a R) := axisBoxJoin (q.1.val,q.2.val)
def boxSplit (z : Model 4) : axisPlane × E2 :=
  (⟨z-normalInclusion (normalProjection z),by
    change normalProjection (_-_) = 0
    rw [map_sub,original_normalProjection_inclusion,sub_self]⟩,normalProjection z)
theorem boxSplit_join (q : axisPlane × E2) : boxSplit (axisBoxJoin q)=q := by
  apply Prod.ext
  · apply Subtype.ext
    change axisBoxJoin q - normalInclusion (normalProjection (axisBoxJoin q))=q.1.val
    rw [join_normproj]; exact add_sub_cancel_right _ _
  · exact join_normproj _
theorem boxJoin_split (z : Model 4) : axisBoxJoin (boxSplit z)=z := by
  exact sub_add_cancel _ _
theorem boxSplit_cont : Continuous boxSplit := by unfold boxSplit; fun_prop
def boxIncl {a : axisPlane} {r R : ℝ} (le : r≤R) (q : axisBox a r) : axisBox a R :=
  (⟨q.1.val,lt_of_lt_of_le q.1.property le⟩,⟨q.2.val,lt_of_lt_of_le q.2.property le⟩)
theorem boxIncl_cont {a : axisPlane} {r R : ℝ} (le : r≤R) : Continuous (boxIncl (a:=a) le) := by
  unfold boxIncl; fun_prop
theorem boxPost_center (a : axisPlane) {R : ℝ} (hR : 0<R) :
    boxPost (boxCenter a hR)=a.val := by simp [boxPost,boxCenter,axisBoxJoin]
def boxFits (b : axisPlane) (s : ℝ) (z : Model 4) :=
  (boxSplit z).1 ∈ Metric.ball b s ∧ ‖(boxSplit z).2‖<s
theorem boxFits_open (b : axisPlane) (s : ℝ) : IsOpen {z | boxFits b s z} :=
  (Metric.isOpen_ball.preimage (continuous_fst.comp boxSplit_cont)).inter
    (isOpen_lt (continuous_snd.comp boxSplit_cont).norm continuous_const)
theorem boxFits_center (b : axisPlane) {s : ℝ} (hs : 0<s) : boxFits b s b.val := by
  have eq : boxSplit b.val=(b,0) := by
    have hh := boxSplit_join (b,0)
    simpa only [axisBoxJoin,map_zero,add_zero] using hh
  exact ⟨by simpa only [eq] using (Metric.mem_ball_self hs : b∈Metric.ball b s),
    by simp only [eq,norm_zero]; exact hs⟩
def boxRestrict {a : axisPlane} {r : ℝ} (z : Model 4) (h : boxFits a r z) : axisBox a r :=
  (⟨(boxSplit z).1,h.1⟩,⟨(boxSplit z).2,h.2⟩)
theorem boxPost_restrict {a : axisPlane} {r : ℝ} (z : Model 4) (h : boxFits a r z) :
    boxPost (boxRestrict z h)=z := boxJoin_split _
theorem exists_box_shrink {a b : axisPlane} {R s : ℝ} (hR : 0<R) (hs : 0<s)
    (G : C(axisBox a R,Model 4)) (hG : G (boxCenter a hR)=b.val) :
    ∃ r : ℝ, ∃ hr : 0<r, ∃ le : r≤R, ∀ q : axisBox a r, boxFits b s (G (boxIncl le q)) := by
  have hh : {q | boxFits b s (G q)} ∈ 𝓝 (boxCenter a hR) :=
    ((boxFits_open b s).preimage G.continuous).mem_nhds (show boxFits b s (G (boxCenter a hR)) by rw [hG]; exact boxFits_center b hs)
  obtain ⟨e,he,hsub⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨min R e,lt_min hR he,min_le_left _ _,?_⟩
  intro q
  apply hsub
  change dist _ _ < e
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨lt_of_lt_of_le q.1.property (min_le_right _ _),?_⟩
  change dist q.2.val 0 < e
  rw [dist_zero_right]
  exact lt_of_lt_of_le q.2.property (min_le_right _ _)
theorem boxRestrict_cont {T : Type*} [TopologicalSpace T] {a : axisPlane} {r : ℝ} (f : C(T,Model 4))
    (h : ∀ t, boxFits a r (f t)) : Continuous (fun t=>boxRestrict (f t) (h t)) := by
  unfold boxRestrict
  exact ((continuous_fst.comp (boxSplit_cont.comp f.continuous)).subtype_mk _).prodMk
    ((continuous_snd.comp (boxSplit_cont.comp f.continuous)).subtype_mk _)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.exists_box_shrink
