import KnotHolonomy.Dots.Development.FlatCorrespondence.DiscreteBundleTransport

/-!
# The actual linear part of primitive-cover monodromy

The difference of two actual affine covering lifts is proved continuous in the
native associated discrete linear bundle, then native covering uniqueness
identifies it with its actual linear lift. No affine monodromy law is assumed.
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
  (q : ι → X → F)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q i j x.val))

/-- The actual linear discrete bundle, realized as the zero-primitive affine bundle. -/
def linearDiscreteBundleCore : FiberBundleCore ι X (DiscretePrimitiveFiber F) :=
  primitiveTorsorCore Z (fun _ _ => 0) hlinear (by
    intro i j
    exact (hlinear i j).comp (fun L : F →L[ℝ] F => (0 : F) - L 0))

/-- Difference is only formed after supplying the actual common-base equality. -/
def primitiveDifferencePoint (e f : (primitiveTorsorCore Z q hlinear hshift).TotalSpace)
    (_hbase : e.proj = f.proj) : (linearDiscreteBundleCore Z hlinear).TotalSpace :=
  ⟨e.proj, ⟨discreteBundleValue (primitiveTorsorCore Z q hlinear hshift) e -
    discreteBundleValue (primitiveTorsorCore Z q hlinear hshift) f⟩⟩

/-- Actual affine coordinate shifts cancel in the difference of two points in one fiber. -/
theorem primitiveDifferencePoint_chart (i : ι)
    (e f : (primitiveTorsorCore Z q hlinear hshift).TotalSpace) (hbase : e.proj = f.proj) :
    (((linearDiscreteBundleCore Z hlinear).localTriv i (primitiveDifferencePoint Z hlinear q hshift e f hbase)).2).value =
      (((primitiveTorsorCore Z q hlinear hshift).localTriv i e).2).value -
      (((primitiveTorsorCore Z q hlinear hshift).localTriv i f).2).value := by
  rcases e with ⟨x, u⟩
  rcases f with ⟨y, v⟩
  change x = y at hbase
  subst y
  change Z.coordChange (Z.indexAt x) i x ((show DiscretePrimitiveFiber F from u).value - (show DiscretePrimitiveFiber F from v).value) -
      (0 - Z.coordChange (Z.indexAt x) i x 0) =
    (Z.coordChange (Z.indexAt x) i x (show DiscretePrimitiveFiber F from u).value - primitiveShift Z q (Z.indexAt x) i x) -
      (Z.coordChange (Z.indexAt x) i x (show DiscretePrimitiveFiber F from v).value - primitiveShift Z q (Z.indexAt x) i x)
  rw [map_zero, sub_self, sub_zero, map_sub]
  abel

/-- The actual difference curve of two native primitive-cover lifts. -/
def primitiveDifferenceCurve {a z : X} (γ : Path a z) (u v : F) (t : I) :
    (linearDiscreteBundleCore Z hlinear).TotalSpace :=
  primitiveDifferencePoint Z hlinear q hshift
    (discretePathLift (primitiveTorsorCore Z q hlinear hshift) γ u t)
    (discretePathLift (primitiveTorsorCore Z q hlinear hshift) γ v t)
    ((discretePathLift_projection _ γ u t).trans (discretePathLift_projection _ γ v t).symm)

@[simp] theorem primitiveDifferenceCurve_proj {a z : X} (γ : Path a z) (u v : F) (t : I) :
    (primitiveDifferenceCurve Z hlinear q hshift γ u v t).proj = γ t := by
  change (discretePathLift (primitiveTorsorCore Z q hlinear hshift) γ u t).proj = γ t
  exact discretePathLift_projection _ γ u t

/-- Continuity is proved in the true linear-bundle topology using actual local charts. -/
theorem primitiveDifferenceCurve_continuous {a z : X} (γ : Path a z) (u v : F) :
    Continuous (primitiveDifferenceCurve Z hlinear q hshift γ u v) := by
  apply continuous_discreteCurve_of_local_germs (linearDiscreteBundleCore Z hlinear)
    (primitiveDifferenceCurve Z hlinear q hshift γ u v)
  · simpa only [primitiveDifferenceCurve_proj] using γ.continuous
  · intro t i ht
    have hu : (discretePathLift (primitiveTorsorCore Z q hlinear hshift) γ u t).proj ∈
        (primitiveTorsorCore Z q hlinear hshift).baseSet i := ht
    have hv : (discretePathLift (primitiveTorsorCore Z q hlinear hshift) γ v t).proj ∈
        (primitiveTorsorCore Z q hlinear hshift).baseSet i := by
      simpa only [discretePathLift_projection] using hu
    filter_upwards [discreteCurve_local_germ _ _ (discretePathLift _ γ u).continuous t i hu,
      discreteCurve_local_germ _ _ (discretePathLift _ γ v).continuous t i hv] with s hsU hsV
    apply DiscretePrimitiveFiber.ext
    dsimp only [primitiveDifferenceCurve]
    rw [primitiveDifferencePoint_chart, primitiveDifferencePoint_chart, hsU, hsV]

/-- Native covering uniqueness identifies the difference of two affine lifts
with the actual linear lift of the initial difference. -/
theorem primitivePathLift_difference {a z : X} (γ : Path a z) (u v : F) (t : I) :
    discreteBundleValue (primitiveTorsorCore Z q hlinear hshift)
        (discretePathLift (primitiveTorsorCore Z q hlinear hshift) γ u t) -
      discreteBundleValue (primitiveTorsorCore Z q hlinear hshift)
        (discretePathLift (primitiveTorsorCore Z q hlinear hshift) γ v t) =
    discreteBundleValue (linearDiscreteBundleCore Z hlinear)
      (discretePathLift (linearDiscreteBundleCore Z hlinear) γ (u - v) t) := by
  have h := discretePathLift_unique (linearDiscreteBundleCore Z hlinear) γ (u - v)
    (primitiveDifferenceCurve Z hlinear q hshift γ u v)
    (primitiveDifferenceCurve_continuous Z hlinear q hshift γ u v)
    (primitiveDifferenceCurve_proj Z hlinear q hshift γ u v) (by
      simp only [primitiveDifferenceCurve, discretePathLift_zero]
      rfl)
  exact congrArg (discreteBundleValue (linearDiscreteBundleCore Z hlinear)) (congrFun h t)

/-- The difference formula descends through native path homotopy by the native
covering monodromy construction itself. -/
theorem primitiveMonodromy_difference {a z : X} (γ : Path.Homotopic.Quotient a z) (u v : F) :
    discreteMonodromyValue (primitiveTorsorCore Z q hlinear hshift) γ u -
      discreteMonodromyValue (primitiveTorsorCore Z q hlinear hshift) γ v =
    discreteMonodromyValue (linearDiscreteBundleCore Z hlinear) γ (u - v) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  exact primitivePathLift_difference Z hlinear q hshift γ u v 1

end KnotHolonomy.Dots.Development.FlatCorrespondence
