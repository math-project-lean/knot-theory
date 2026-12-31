import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveLinearTransport

/-!
# Linear combinations of actual affine covering lifts

Local primitive identities are needed only on their actual chart domains. The
pointwise linear combination of two native lifts is proved continuous in the
third affine bundle and is identified by native covering uniqueness. This is the
geometric additivity input for the actual de Rham obstruction.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology Bundle Filter unitInterval
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {X F ι : Type*} [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Z : VectorBundleCore ℝ X F ι)
  (hlinear : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => Z.coordChange i j x.val))
  (q₁ q₂ q₃ : ι → X → F)
  (h₁ : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q₁ i j x.val))
  (h₂ : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q₂ i j x.val))
  (h₃ : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q₃ i j x.val))
  (r s : ℝ)

/-- The actual fiberwise linear combination, with a required common-base equality. -/
def primitiveCombinationPoint
    (e : (primitiveTorsorCore Z q₁ hlinear h₁).TotalSpace)
    (f : (primitiveTorsorCore Z q₂ hlinear h₂).TotalSpace) (_hbase : e.proj = f.proj) :
    (primitiveTorsorCore Z q₃ hlinear h₃).TotalSpace :=
  ⟨e.proj, ⟨r • discreteBundleValue (primitiveTorsorCore Z q₁ hlinear h₁) e +
    s • discreteBundleValue (primitiveTorsorCore Z q₂ hlinear h₂) f⟩⟩

/-- Local primitive linearity forces the exact affine local-coordinate identity. -/
theorem primitiveCombinationPoint_chart
    (hq : ∀ i x, x ∈ Z.baseSet i → q₃ i x = r • q₁ i x + s • q₂ i x)
    (i : ι) (e : (primitiveTorsorCore Z q₁ hlinear h₁).TotalSpace)
    (f : (primitiveTorsorCore Z q₂ hlinear h₂).TotalSpace) (hbase : e.proj = f.proj)
    (hx : e.proj ∈ Z.baseSet i) :
    (((primitiveTorsorCore Z q₃ hlinear h₃).localTriv i
      (primitiveCombinationPoint Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s e f hbase)).2).value =
      r • (((primitiveTorsorCore Z q₁ hlinear h₁).localTriv i e).2).value +
      s • (((primitiveTorsorCore Z q₂ hlinear h₂).localTriv i f).2).value := by
  rcases e with ⟨x, u⟩
  rcases f with ⟨y, v⟩
  change x = y at hbase
  subst y
  change Z.coordChange (Z.indexAt x) i x
    (r • (show DiscretePrimitiveFiber F from u).value + s • (show DiscretePrimitiveFiber F from v).value) -
    (q₃ i x - Z.coordChange (Z.indexAt x) i x (q₃ (Z.indexAt x) x)) =
    r • (Z.coordChange (Z.indexAt x) i x (show DiscretePrimitiveFiber F from u).value -
      (q₁ i x - Z.coordChange (Z.indexAt x) i x (q₁ (Z.indexAt x) x))) +
    s • (Z.coordChange (Z.indexAt x) i x (show DiscretePrimitiveFiber F from v).value -
      (q₂ i x - Z.coordChange (Z.indexAt x) i x (q₂ (Z.indexAt x) x)))
  rw [hq i x hx, hq (Z.indexAt x) x (Z.mem_baseSet_at x)]
  simp only [map_add, map_smul, smul_sub]
  abel

/-- The pointwise actual combination of two genuine covering lifts. -/
def primitiveCombinationCurve {a z : X} (γ : Path a z) (u v : F) (t : I) :
    (primitiveTorsorCore Z q₃ hlinear h₃).TotalSpace :=
  primitiveCombinationPoint Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s
    (discretePathLift (primitiveTorsorCore Z q₁ hlinear h₁) γ u t)
    (discretePathLift (primitiveTorsorCore Z q₂ hlinear h₂) γ v t)
    ((discretePathLift_projection _ γ u t).trans (discretePathLift_projection _ γ v t).symm)

@[simp] theorem primitiveCombinationCurve_proj {a z : X} (γ : Path a z) (u v : F) (t : I) :
    (primitiveCombinationCurve Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s γ u v t).proj = γ t := by
  change (discretePathLift (primitiveTorsorCore Z q₁ hlinear h₁) γ u t).proj = γ t
  exact discretePathLift_projection _ γ u t

/-- Continuity follows in the actual third-cover topology from constant local coordinates. -/
theorem primitiveCombinationCurve_continuous
    (hq : ∀ i x, x ∈ Z.baseSet i → q₃ i x = r • q₁ i x + s • q₂ i x)
    {a z : X} (γ : Path a z) (u v : F) :
    Continuous (primitiveCombinationCurve Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s γ u v) := by
  apply continuous_discreteCurve_of_local_germs (primitiveTorsorCore Z q₃ hlinear h₃)
    (primitiveCombinationCurve Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s γ u v)
  · simpa only [primitiveCombinationCurve_proj] using γ.continuous
  · intro t i ht
    have ht' : γ t ∈ Z.baseSet i := by
      change (primitiveCombinationCurve Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s γ u v t).proj ∈ Z.baseSet i at ht
      simpa only [primitiveCombinationCurve_proj] using ht
    have hu : (discretePathLift (primitiveTorsorCore Z q₁ hlinear h₁) γ u t).proj ∈ Z.baseSet i := by
      rw [discretePathLift_projection]; exact ht'
    have hv : (discretePathLift (primitiveTorsorCore Z q₂ hlinear h₂) γ v t).proj ∈ Z.baseSet i := by
      rw [discretePathLift_projection]; exact ht'
    filter_upwards [discreteCurve_local_germ (primitiveTorsorCore Z q₁ hlinear h₁) _
      (discretePathLift (primitiveTorsorCore Z q₁ hlinear h₁) γ u).continuous t i hu,
      discreteCurve_local_germ (primitiveTorsorCore Z q₂ hlinear h₂) _
      (discretePathLift (primitiveTorsorCore Z q₂ hlinear h₂) γ v).continuous t i hv,
      γ.continuous.continuousAt.preimage_mem_nhds ((Z.isOpen_baseSet i).mem_nhds ht')]
      with t' hU hV htU
    have htU' : (discretePathLift (primitiveTorsorCore Z q₁ hlinear h₁) γ u t').proj ∈ Z.baseSet i := by
      rw [discretePathLift_projection]; exact htU
    apply DiscretePrimitiveFiber.ext
    dsimp only [primitiveCombinationCurve]
    rw [primitiveCombinationPoint_chart Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s hq i _ _ _ htU',
      primitiveCombinationPoint_chart Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s hq i _ _ _ hu, hU, hV]

/-- Native uniqueness identifies the combination with the actual third covering lift. -/
theorem primitiveCombinationCurve_eq_lift
    (hq : ∀ i x, x ∈ Z.baseSet i → q₃ i x = r • q₁ i x + s • q₂ i x)
    {a z : X} (γ : Path a z) (u v : F) :
    primitiveCombinationCurve Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s γ u v =
      discretePathLift (primitiveTorsorCore Z q₃ hlinear h₃) γ (r • u + s • v) := by
  apply discretePathLift_unique (primitiveTorsorCore Z q₃ hlinear h₃) γ (r • u + s • v)
  · exact primitiveCombinationCurve_continuous Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s hq γ u v
  · exact primitiveCombinationCurve_proj Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s γ u v
  · simp only [primitiveCombinationCurve, discretePathLift_zero]
    rfl

/-- Genuine native monodromy respects actual local linear combinations of primitives. -/
theorem primitiveMonodromy_combination
    (hq : ∀ i x, x ∈ Z.baseSet i → q₃ i x = r • q₁ i x + s • q₂ i x)
    {a z : X} (γ : Path.Homotopic.Quotient a z) (u v : F) :
    discreteMonodromyValue (primitiveTorsorCore Z q₃ hlinear h₃) γ (r • u + s • v) =
      r • discreteMonodromyValue (primitiveTorsorCore Z q₁ hlinear h₁) γ u +
      s • discreteMonodromyValue (primitiveTorsorCore Z q₂ hlinear h₂) γ v := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  exact (congrArg (discreteBundleValue (primitiveTorsorCore Z q₃ hlinear h₃))
    (congrFun (primitiveCombinationCurve_eq_lift Z hlinear q₁ q₂ q₃ h₁ h₂ h₃ r s hq γ u v) 1)).symm

end KnotHolonomy.Dots.Development.FlatCorrespondence
