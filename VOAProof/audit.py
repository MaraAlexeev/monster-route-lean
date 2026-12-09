"""Check coverage and reject unexpected dependencies in a Lean build transcript.

This complements the compiler. It does not infer whether theorem hypotheses
are true. Read the printed types for the mathematical scope of each claim.
"""
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
report = Path(sys.argv[1]).read_text()
mode = sys.argv[2]
allowed = {"propext", "Classical.choice", "Quot.sound"}
if re.search(r"\berror(?:\(|:)|sorryAx|ofReduceBool|ofReduceNat|declaration uses .sorry.", report):
    raise SystemExit("Compiler error or unexpected dependency in the transcript")
entries = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report, re.M)
for name, deps in entries:
    unexpected = {s.strip() for s in deps.split(",")} - allowed
    if unexpected:
        raise SystemExit(f"{name} has unexpected dependencies {unexpected}")
checked = re.findall(r"^Checking (\w+)$", report, re.M)
if not entries or not checked or len(checked) != len(set(checked)):
    raise SystemExit("Missing checks or duplicate module names")
if mode in {"endpoint", "mirror", "cfsg"}:
    # Check every requested report against its own module, in source order.
    # Lean prints fully qualified names even inside a namespace.
    for module, block in re.findall(r"(?ms)^Checking (\w+)\n(.*?)(?=^Checking |\Z)", report):
        source = next(folder / (module + ".lean")
                      for folder in (here, here.parent, here / "Bridge")
                      if (folder / (module + ".lean")).is_file())
        requested = re.findall(r"(?m)^\s*#print axioms\s+(\S+)", source.read_text())
        printed = re.findall(
            r"(?m)^'([^']+)' (?:depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",
            block,
        )
        if len(requested) != len(printed):
            raise SystemExit(f"{module} requested {len(requested)} reports and printed {len(printed)}")
        for short, full in zip(requested, printed):
            if full != short and not full.endswith("." + short):
                raise SystemExit(f"{module} requested {short} but printed {full}")
    expected = {p.stem for d in (here, here.parent) for p in d.glob("*.lean")}
    if mode in {"mirror", "cfsg"}:
        expected.add("WithGeneration")
    if mode != "cfsg":
        expected.remove("WithCFSG")
    if expected != set(checked):
        raise SystemExit(f"Module coverage mismatch {expected ^ set(checked)}")
    names = {name for name, _ in entries}
    for name in ("both_constructions", "first_edge", "attainment", "attain_of_two", "explicit_route", "lower_bounds", "exact_minima", "route", "current_trichotomy",
                 "endpoint_character", "middle_structure", "two_step_profiles",
                 "character_first_order", "least_character_orders", "forced_passage",
                 "Frame.sugawara", "Frame.shell_basis", "shortest_count", "Frame.lattice_geometry",
                 "highest_line", "charge_isometry", "common_passage", "forced_leech", "abelian_unique", "recognize_leech", "classify_currents",
                 "twisted_irreducible", "moon_of_fixed", "leech_fixed_cofinite", "plus_cofinite", "moon_cofinite",
                 "ZhuTest.positive_trace",
                 "ZhuTest.lattice_energy",
                 "ZhuTest.gradedLine",
                 "ZhuTest.trace_frame",
                 "ZhuTest.trace_criterion",
                 "ZhuTest.sixth_value",
                 "ZhuTest.energy_zero",
                 "ZhuTest.axis_sum",
                 "ZhuTest.trace_of_sixth",
                 "ZhuTest.descend_one",
                 "ZhuTest.descend_two",
                 "ZhuTest.fixed_descendant",
                 "ZhuTest.moon_primary",
                 "ZhuTest.pair_two",
                 "ZhuTest.orbit_six",
                 "ZhuTest.neutral_seven",
                 "ZhuTest.line_trace",
                 "ZhuTest.lines_checked",
                 "ZhuTest.moon_energy_rational",
                 "ZhuTest.trace_iff_dimension",
                 "ZhuTest.trace_from_invariants",
                 "ZhuTest.moon_of_trace",
                 "ZhuTest.attain_of_trace",
                 "ZhuTest.route_of_trace",
                 "ZhuTest.invariant_pair",
                 "ZhuTest.mean_plus",
                 "ZhuTest.leech_lines_exist",
                 "ZhuTest.difference_zero",
                 "ZhuTest.shell_relation",
                 "ZhuTest.trace_from_shell",
                 "ZhuTest.polynomial_moments",
                 "ZhuTest.shell_expansion",
                 "ZhuTest.mix_two",
                 "ZhuTest.mix_four",
                 "ZhuTest.mix_cube",
                 "ZhuTest.mix_six",
                 "ZhuTest.shell_polynomial",
                 "ZhuTest.qp_on",
                 "ZhuTest.boson_pair",
                 "ZhuTest.quadratic_polynomial",
                 "ZhuTest.raise_neutral",
                 "ZhuTest.raise_product",
                 "ZhuTest.raise_one_4",
                 "ZhuTest.shell_equations",
                 "ZhuTest.sixth_membership",
                 "ZhuTest.trace_zero",
                 "ZhuTest.moon_dimension",
                 "ZhuTest.moon_two",
                 "moon_modules", "moon_rational", "moon_holomorphic", "moon_good",
                 "second_edge", "shortest_walk", "remaining_route",
                 "inversion_unique_neighbor", "optimal_destination", "sharp_destination", "optimal_group", "full_of_neighbors",
                 "Lifts.pairing", "Lifts.on_exp", "Lifts.free_of_quiet", "Lifts.period", "Lifts.exact_order",
                 "Lifts.same_lift", "Lifts.finite_actions", "Lifts.representatives", "pull_cyclic", "concrete_source",
                 "concrete_leech", "finite_reduction", "finite_orders", "full_of_cases",
                 "first_present", "unique_for_first", "recognized_iff_first", "generator_reduction", "full_of_generators",
                 "finite_candidates", "candidates_eq", "full_of_singleton",
                 "leech_frame", "leech_spectrum", "spectrum_reduction", "trace_integral", "phase_trace",
                 "prime_energy", "prime_reduction", "unit_phase", "prime_levels", "prime_two",
                 "reading_iff", "leech_coefficient", "reading_reduction", "full_of_readings",
                 "one_reading_iff", "one_construction_iff", "orbit_reduction", "full_of_orbits",
                 "candidate_dims", "candidate_table_iff", "table_reduction", "finite_window", "full_of_tables",
                 "sign_conjugate", "sign_destination", "remaining_iff", "full_of_remaining",
                 "selected_power", "change_generator", "generator_iff", "SameTurn.targets_eq",
                 "SameTurn.recognized", "Lifts.lift_isometry", "Lifts.turn_iff", "Lifts.class_destination",
                 "Covers.suffices", "class_reduction", "full_of_classes",
                 "Quartic.lap_lin", "Quartic.cross_q", "Quartic.radial4", "Quartic.shell_moments",
                 "Quartic.quartic_bound", "Quartic.matrix_action", "Quartic.transport_traces",
                 "Quartic.passes_of_angles", "Quartic.quiet_angles",
                 "Quartic.equal_orders", "Quartic.integral_angles", "Quartic.totient_limit",
                 "Quartic.mem_block", "Quartic.block_size", "Quartic.decompose_blocks", "Quartic.whole_spectrum",
                 "Quartic.ram_correct", "Quartic.score_nonneg", "Quartic.checked_gap",
                 "Quartic.in_pool", "Quartic.tree_sound", "Quartic.exhausted",
                 "Quartic.bounds", "Quartic.above_one", "Quartic.strict_energy", "Quartic.no_massless",
                 "positive_of_realized", "leech_of_positive", "neighbors_of_positive", "full_of_positive",
                 "Quartic.has_shape", "Quartic.shape_data", "Quartic.frame_condition",
                 "Quartic.neighbors_of_frames", "Quartic.full_of_frames", "Quartic.unit_grid",
                 "Quartic.consecutive", "Quartic.integral_levels", "Quartic.at_two_iff",
                 "fits_of_auxiliary", "moon_of_references", "full_of_references",
                 "use_of_same", "auxiliary_of_fields", "references_of_fields", "full_of_fields",
                 "moon_tests_iff", "moon_cutoff", "Quartic.grid_iff", "Quartic.full_of_grid",
                 "first_order_bound", "optimal_pair", "least_orders", "sharp_route", "route_of_identifications",
                 "ZhuTest.frame_scalar", "ZhuTest.triality_cover", "ZhuTest.lattice_cover",
                 "ZhuTest.dimension_two_iff", "ZhuTest.moon_of_two", "ZhuTest.route_of_two",
                 "ZhuTest.bottom_translation", "ZhuTest.lift", "ZhuTest.both", "ZhuTest.finite_test",
                 "ZhuTest.dimension_iff", "moon_finite_test", "moon_of_dimension", "route_of_dimension",
                 "initial_good", "leech_good", "middle_leech", "inversion_forced", "contains_plus", "two_step_plus", "unimodular_modules",
                 "LatticeData.module_properties", "LatticeData.spectrum", "LatticeData.highest_basis",
                 "shift_of_fock", "Copies.holomorphic", "Copies.rational", "joint_decompose", "oscillator_span",
                 "Frame.Lines.cocycle", "Frame.leech_products", "Frame.LeechLines.recursion",
                 "Frame.total", "Model.align_pair", "Model.compare_inj", "Model.unique",
                 "Kissing.System.interpolate", "Kissing.System.moments", "Kissing.generated",
                 "Kissing.axes_exist", "Kissing.shell_perfect", "Kissing.Axes.self_dual",
                 "Kissing.Extremal.dodecad", "Kissing.Mark.normalize", "Kissing.equivalent",
                 "Kissing.golay_unique", "leech_shell", "leech_unique", "kissing_unique",
                 "Frame.leech_isometry"):
        if "MonsterRoute.Canonical." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in "homogeneous_jordan centralizer_semisimple fixed_semisimple centralizer_comm stable_cartan orbit_neighborhood cartan_as_engel regular_cartan regular_connected local_conjugate cartan_conjugacy current_cartan current_coordinates lattice_cartan permutes_lines root_isometry regular_weight chamber_rigid block_perm return_pow current_roots unrestricted_order".split():
        if "MonsterRoute.Periodic." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ("vertical", "compare_readings", "same_coefficient_iff"):
        if "MonsterRoute.Products.FixedCopy." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ("odd_series", "even_pole", "odd_pole", "energy_cubic", "represents",
                 "unit_norm", "odd_product", "odd_trace", "scalar_trace", "operator_exists",
                 "trace_six", "sign_cubic", "sign_bottom", "sign_restores"):
        if "MonsterRoute.Involutions." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ("expand", "commute", "Seeds.negative", "Seeds.closed", "Seeds.identify",
                 "cut_exists", "Table.identify", "table_iff"):
        if "MonsterRoute.Tables." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ("shifts", "above", "finite_iterate", "stable", "separate", "detect", "lower",
                 "bound", "uniform", "same_target", "finite_targets",
                 "lift_weight", "no_massless", "eigenframe", "contraction", "highest_energy",
                 "energy_formula", "raise", "balance", "ceiling", "square_on_currents",
                 "opposite_phase", "lowering_sum", "avoids", "gap_of_unit", "generator_gap",
                 "turn_test", "spectrum", "gap_iff", "equal_mult",
                 "iterate", "relative_pair", "relative_level", "shift_comm", "read_negative",
                 "propagate", "pair_lead", "invariant_charge", "strip", "invariant_word",
                 "separate_families", "coin_finite", "rotation_comm", "balanced",
                 "orbit_meets", "one_destination", "choose_twist",
                 "project_blocks", "action_cut", "Sample.diag_apply", "Sample.diag_off",
                 "same_fixed", "same_below", "same_of_ground_trace", "same_tests",
                 "target_tests", "common_cutoff", "trace_transport", "finite_classification"):
        if "MonsterRoute.Fractional." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ("primitive", "Associator.normalize", "Braiding.normalize", "Periods.integrate",
                 "Cocycle.normalize", "normalize_glue", "normalize_cycle", "cancel_exchange",
                 "Fields.neutral", "Fields.product", "Fields.locality", "Conformal.truncated",
                 "Conformal.build", "circle_extension", "cyclic_extension", "Summands.core",
                 "Summands.copies", "trace_zero", "build_from_trace", "Summands.root_pair",
                 "Summands.auxiliary", "Summands.destination"):
        if "MonsterRoute.Gluing." + name not in names:
            raise SystemExit(f"Missing gluing report for {name}")
    for name in ("Roots.flip_h", "Roots.flip_k", "Roots.peak_flip", "Neutral.symmetry",
                 "place_by_reflection", "isotropic", "shifted_value", "selects", "current_weight",
                 "Plane.bracket", "Plane.roots", "glue_isotropic", "glue_selects",
                 "opposite_partner", "Core.no_current", "Core.plane", "Core.reflection",
                 "Core.exchange", "fixed_quiet", "Copies.auxiliary", "Core.energy",
                 "Core.fricke_current", "MixedCopies.identify", "ExtensionData.auxiliary", "ExtensionData.destination"):
        if "MonsterRoute.Reflection." + name not in names:
            raise SystemExit(f"Missing reflection report for {name}")
    for name in ("atom_profile", "moment_profile", "moment_sum", "repeat_limit", "term_sum",
                 "lambert_limit", "thermal_limit", "reads.det", "dependent", "limits_proper",
                 "repeats_reads", "coeff_convolution", "thermal_reads", "shifted_binomial",
                 "bracket_expansion", "trace_pair", "recover", "Offset.choose", "comm_read", "ground",
                 "halves", "circle_trace", "ward", "square_span", "head_diff", "head_product",
                 "heads_span", "weighted_leading", "circle_first", "product_eq", "low_window",
                 "full_window", "reached_all", "span_product", "limit_product", "trace_rank",
                 "proportional", "unique_twist", "holomorphic_dimension", "eliminate",
                 "universal_ratio", "evaluate_coefficient", "read_truncated", "window_ratio",
                 "certifies_sound", "certifies_complete", "energy_iff", "leading_limit", "ratio_limit",
                 "cold_reading", "cold_energy", "propagate", "controlled_stable", "common",
                 "scalar_solution", "cold_solutions", "recover_level", "conformal_level",
                 "occupied_iff", "level_iff", "Twining.repeats_reads", "Twining.coeff_convolution",
                 "Twining.recover", "Twining.rotate", "Twining.inserted_circle", "Twining.ward",
                 "Twining.aut_phase", "Twining.wind_sum", "Twining.starts_zero",
                 "Twining.span_ordinary", "Twining.ratio", "Twining.formal_energy",
                 "Twining.weighted_trace", "Twining.moon_trace", "simple_trace", "simple_ward",
                 "eval_simple", "both_poles", "derivative_reads", "Twining.energy_converges",
                 "hot_sequence", "Twining.hot_trace", "Twining.slope_of_rotation", "Twining.scale_mode",
                 "Twining.scale_phase", "Twining.invariant_zero", "Twining.pull_filtered",
                 "Twining.pull_vanish", "Twining.rotation_of_scalar", "Twining.correction_step",
                 "Twining.scalar_expansion", "Twining.scalar_base", "Twining.centered_formula",
                 "Twining.rotates_of_lambert", "Periods.difference", "Periods.cancel_step",
                 "Periods.swap", "Periods.select", "Periods.phase_lipschitz", "Periods.exchange",
                 "Periods.axis", "Periods.normal_factor", "Periods.fourier_axis",
                 "Periods.axis_exchange", "Twining.constant_shift", "Twining.cold_read",
                 "Twining.hot_read", "Twining.lambert_rotation", "Twining.lowest_from_insertion",
                 "Twining.visible_on_bottom", "Twining.next_level", "Twining.spacing_period",
                 "Twining.exact_spacing", "Twining.transfer_on", "Twining.transfer",
                 "Twining.character_comparison", "Twining.pole_spacing", "Twining.expansion_weight",
                 "Twining.stretched_at", "Twining.stretched", "Twining.pole_weight",
                 "Twining.pole_expansion", "Twining.regular_expansion", "Twining.alternatives",
                 "Twining.common_grid", "Twining.cusp_grid", "Twining.pole_bound",
                 "Twining.remove_zeros", "Twining.finite_period"):
        if "MonsterRoute.Heat." + name not in names:
            raise SystemExit(f"Missing twisted trace report for {name}")
    # Branch and sector reports
    for name in ("distinct", "clears", "compare", "detects", "disjoint", "integral_branch",
                 "placement_does_not_extend", "move_does_not_extend", "reflection_does_not_extend",
                 "every_phase", "fractional_mode", "fixed_span", "integral_simple", "every_residue",
                 "live_strip", "fricke_support", "generator_sectors", "decompose", "inequivalent"):
        if "MonsterRoute.Branches." + name not in names:
            raise SystemExit(f"Missing branch or sector report for {name}")
    # Cusp and replication reports
    for name in ("reduce_level", "zero_level", "rate_bound", "dominant", "sign_gap", "cusp_rate",
                 "bounded_cusps", "column_rate", "shift_rate", "scale_rate", "global_rate", "rate_at_S",
                 "every_pole", "pole_width", "exact_pole", "reduce_denominator", "exact_match",
                 "simple_poles", "real_cusp", "half_phase", "standard_phase", "inverse_rate",
                 "four_dvd", "twice_odd_denominator", "even_poles", "constant_at_level", "half_normal",
                 "half_at_pole", "pair_pole", "odd_function", "orbit_standard", "transport",
                 "separated", "no_even_support", "unshifted", "first_obstruction", "Realized.sum",
                 "zero_leading", "delta_jet", "local_size", "same_denominator", "marked_order",
                 "split_column", "scaled_delta", "build_product", "marked_gap", "unit_exists",
                 "signed_value", "toggle", "marks_mul", "marked_zero", "outside", "no_zero",
                 "fricke_rate", "fricke_symmetry", "fricke_dimensions", "fricke_iff",
                 "leech_iff_nonfricke", "full_of_fricke_products"):
        if "MonsterRoute.Modular." + name not in names:
            raise SystemExit(f"Missing modular function report for {name}")
    for name in ("one_twist", "one_turn", "lift_over", "lift_coprime", "coprime_lift_unique", "common_copy_over",
                 "Lifts.commuting_inversion", "odd_common", "Quartic.mixed_weight",
                 "Quartic.prime_mixed_weight", "Quartic.mixed_ready",
                 "Quartic.mixed_identifies", "Quartic.mixed_at_two", "Quartic.mixed_at_two_of_one",
                 "Quartic.radial5", "Quartic.signed_sum", "Quartic.line_cancel",
                 "Quartic.PeriodSearch.tree_sound", "Quartic.PeriodSearch.exhausted",
                 "Quartic.signed_cancel_square", "Quartic.odd_eq", "Quartic.force_block",
                 "Quartic.covers_periods", "Quartic.lattice_eigenvalue_of_check", "return_by_check",
                 "primitive_lattice_eigenvalue", "returns_iff", "quiet_iff_no_reading",
                 "reference_iff_reflection", "full_of_reflections",
                 "quiet_weight", "full_of_cusps", "inserted_function", "weight_from_cusp",
                 "weight_from_interior_zero", "fricke_weight", "full_of_products", "full_of_nonvanishing", "full_of_one", "unit_destination", "sign_test", "full_of_energy",
                 "current_survives", "power_necessary", "generator_sufficient", "prime_readings",
                 "return_period", "prime_power_return", "full_of_currents"):
        if "MonsterRoute.Canonical." + name not in names:
            raise SystemExit(f"Missing uniqueness report for {name}")
    for name in ("Match.agree_fixed", "Match.odd_scalar", "Match.odd_product", "Match.rigid",
                 "pull", "restrict_surj", "MoonData.identifies", "inversion_neighbor", "shortest_endpoint"):
        if "MonsterRoute.DoubleCover." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ("rebracket", "assoc", "Based.inverse", "phase_span", "phases", "Covers.powers",
                 "scalar_return", "closes", "close_graph", "paired", "seed", "Match.dual_seed",
                 "Match.rigid", "FixedCopy.compare", "kernel_period", "kernel_power", "primitive_live", "joint_live", "Presentation.equivalent", "Presentation.unique"):
        if "MonsterRoute.Products." + name not in names:
            raise SystemExit(f"Missing cyclic rigidity report for {name}")
    for name in ("translated", "energy_comm", "shifts", "above", "relation", "Relation.reduce",
                 "Relation.charge", "Relation.same_coset", "decode_charge", "transfer",
                 "finite_iterate", "stable_span", "inseparable", "lift_ground", "inversion_unique"):
        if "MonsterRoute.Twist." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ("Regular.alternating", "Test.jacobi", "uniform", "odd_bound",
                 "finite_rows", "row_bound", "fixed_cofinite"):
        if "MonsterRoute.Parity." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ("lift_fixed", "rotation_on_weight", "lift_equivariant", "selected_of_support",
                 "grade_internal", "grade_finite", "grade_positive", "grade_support",
                 "irreducible_of_triangular", "Laws.twist", "shift_of_fields", "Li.coeff_grade",
                 "Li.simple", "Li.vacuum", "Li.truncation", "Li.support", "Li.current",
                 "Li.conformal", "Li.diagonal_action", "Li.shifted_zero", "Li.laws", "Li.sectors",
                 "translate", "translate_exp", "pairing", "left_range", "right_range",
                 "project_eigen", "project_mode", "transfer_range", "transfer_inj",
                 "transfer_dual", "gluing_of_matches", "exponentials", "exponential_generation",
                 "all_matches", "gluing", "sectors_of_jacobi",
                 "Li.creation", "Li.cut_creation", "Li.pull_creation", "Li.integral_nodes",
                 "Li.Poly.interpolate", "Li.coeff_poly", "Li.cut_poly", "Li.cut_bound",
                 "Li.node_identity", "Li.identity", "Li.eligible", "Li.homogeneous",
                 "Li.jacobi", "Li.shift_sectors"):
        if "MonsterRoute.Neighbour." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ("PowerSectors.sector_row", "PowerSectors.disjoint_phases",
                 "PowerSectors.phase_weight", "PowerSectors.selected_lift",
                 "PowerSectors.opposite_grounds", "PowerSectors.integral_charge", "PowerSectors.column",
                 "PowerSectors.across", "PowerSectors.down_span", "PowerSectors.detects_column",
                 "PowerSectors.detects_ordinary", "Canonical.crossing_identifies",
                 "Canonical.Quartic.mixed_half", "Canonical.mirror_crossing",
                 "Products.Strip.identify", "Products.Transfer.strip", "Fractional.shrink_simple"):
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Gluing.axis_trace","Gluing.raw_partner","Gluing.return_by_axes","Modular.full_of_path_products"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ("Canonical.Quartic.mixed_current", "Fractional.Column.Line.exact_order",
                 "Fractional.Column.Extension.raw_eq", "Canonical.HasColumn.extract", "Canonical.Quartic.column_recognizes",
                 "Canonical.Quartic.mixed_admissible", "Canonical.Quartic.odd_recognized_at",
                 "Canonical.Quartic.neighbors_of_even_frames", "Canonical.Quartic.forward_odd",
                 "Canonical.plus_finite", "Canonical.reverse_identifies"):
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in (
        "Canonical.Quartic.OddOrders.classify",
        "Canonical.Quartic.OddOrders.odd_energy",
        "Canonical.Quartic.OddOrders.odd_ready",
        "Canonical.Quartic.OddOrders.odd_at_two",
        "PowerSectors.fricke_return",
        "PowerSectors.charged_return",
        "PowerSectors.dressed_journey",
        "Canonical.Quartic.prime_frame_witness",
        "PowerSectors.sector_three_points",
        "PowerSectors.three_ward",
        "PowerSectors.fricke_series",
        "PowerSectors.column_inverse",
        "PowerSectors.cut_exists",
        "PowerSectors.paired_jacobi",
        "PowerSectors.moving_jacobi",
        "PowerSectors.reverse_series",
        "PowerSectors.half_indices",
        "PowerSectors.translated_ward",
        "Canonical.transfer_halves",
        "Canonical.Quartic.three_from_fields",
        "Fractional.Column.Table.unique",
        "Canonical.ZhuTest.raw_iff",
        "PowerSectors.Desc.change_live",
        "PowerSectors.Desc.change_stable",
        "PowerSectors.Desc.change_injective",
        "PowerSectors.Desc.change_ward",
        "PowerSectors.Desc.actual_change",
        "PowerSectors.Desc.packet_cut",
        "PowerSectors.Desc.packet_law",
        "PowerSectors.Desc.raw_minus",
        "PowerSectors.Desc.raw_plus",
        "PowerSectors.Desc.minus_comm",
        "PowerSectors.Desc.plus_comm",
        "PowerSectors.Desc.passage",
        "PowerSectors.Desc.collapse",
        "PowerSectors.Desc.collapse_other",
        "PowerSectors.Desc.twist_ladder",
        "PowerSectors.Desc.input_x",
        "PowerSectors.Desc.input_y",
        "PowerSectors.Desc.extreme",
        "PowerSectors.Desc.all_pairs",
        "PowerSectors.Desc.derivative_y",
        "PowerSectors.Desc.derivative_x",
        "PowerSectors.Desc.mode_eq",
        "PowerSectors.Desc.mode_cut",
        "Fractional.Column.Boundary.sides",
        "Fractional.Column.Boundary.reverse_sum",
        "Fractional.Column.Boundary.derivative",
        "Fractional.Column.Boundary.full",
        "Fractional.Column.Table.evaluated_observed",
        "Fractional.Column.Test.laws",
        "Fractional.Column.Table.criterion",
        "DoubleCover.Match.rigid",
        "Parity.Test.jacobi_at",
        "Parity.Test.jacobi",
        "Parity.uniform",
        "Parity.odd_bound",
        "Parity.finite_rows",
        "Parity.row_bound",
        "Parity.fixed_cofinite_of_control",
        "Parity.fixed_cofinite",
        "Canonical.leech_fixed_cofinite",
        "Parity.fixed_simple",
        "Parity.descend",
        "Products.FixedCopy.ascend",
        "Canonical.Quartic.sparse_cofinite",
        "Canonical.Quartic.LineAndColumn.raw_finite",
        "Canonical.Quartic.LineAndColumn.compare_zhu",
        "Canonical.Quartic.LineAndColumn.finite_window",
        "Canonical.Quartic.odd_from_zhu",
        "Canonical.Quartic.three_from_zhu",
        "PowerSectors.Desc.vertical_live",
        "PowerSectors.Desc.vertical_grade",
        "PowerSectors.Desc.vertical_lower",
        "PowerSectors.Desc.vertical_dy",
        "PowerSectors.Desc.vertical_dx",
        "PowerSectors.Desc.read_mode",
        "PowerSectors.Desc.read_lower",
        "PowerSectors.Desc.mode_dy",
        "PowerSectors.Desc.mode_dx",
        "PowerSectors.Desc.mode_lower",
        "PowerSectors.Desc.sector_returns",
        "PowerSectors.Desc.native_live",
        "PowerSectors.Desc.half_live",
        "PowerSectors.Desc.covariant",
        "PowerSectors.Desc.fixed_jacobi",
        "PowerSectors.Desc.fixedRow",
        "PowerSectors.Desc.fixedSource",
        "PowerSectors.Desc.column_hom",
        "PowerSectors.Desc.horizontalIO",
        "PowerSectors.Desc.horizontal_jacobi",
        "PowerSectors.Desc.alongForm",
        "PowerSectors.Desc.sourceForm",
        "finite_quiet_strong",
        "Canonical.ZhuTest.bottom_translation",
        "Canonical.ZhuTest.lift",
        "Canonical.ZhuTest.both",
        "Canonical.ZhuTest.silent_derivative",
        "Canonical.ZhuTest.faithful_current",
        "Canonical.ZhuTest.silent_vanish",
        "Canonical.ZhuTest.Neutral.decreases",
        "Canonical.ZhuTest.Neutral.regular",
        "Canonical.ZhuTest.Neutral.all_classes",
        "Canonical.ZhuTest.projected",
        "Canonical.ZhuTest.test_neutral",
        "Canonical.Quartic.LineAndColumn.regular_from_returns",
        "Canonical.Quartic.LineAndColumn.compare_returns",
        "Canonical.Quartic.odd_from_returns",
        "Canonical.Quartic.three_from_returns",
        "Fractional.Column.OldReturns.criterion",
        "Fractional.Column.OldReturns.unique",
        "Fractional.Column.OldReturns.detect_grades",
        "Fractional.Column.OldReturns.separate_weight",
        "Fractional.Column.OldReturns.of_weight",
        "Canonical.ZhuTest.neutral_cut",
        "Canonical.Quartic.LineAndColumn.return_window",
        "PowerSectors.Desc.silent_right",
        "PowerSectors.Desc.silent_left",
        "PowerSectors.Desc.whole_rectangle",
        "PowerSectors.Desc.skew_live",
        "PowerSectors.Desc.skew_test",
    ):
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.short_ordinary","PowerSectors.Desc.short_twisted"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.first_read","PowerSectors.Desc.first_live"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.remove_pair","PowerSectors.Desc.toDual","PowerSectors.Desc.removeDual_ne"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['Seeds.stable', 'Seeds.System.bijective', 'Seeds.System.singular', 'Seeds.System.build', 'Seeds.Cycle.system', 'Seeds.Cycle.line', 'Seeds.Current.commute', 'Seeds.Stress.recover', 'Seeds.Stress.trunc', 'Seeds.Cycle.isSimple', 'Seeds.Adjacent.simple', 'Seeds.Adjacent.first', 'Seeds.Adjacent.new_field', 'Canonical.Quartic.Placement.self', 'Canonical.Quartic.Placement.neutral_test', 'Canonical.Quartic.Placement.prepare', 'Canonical.Quartic.Placement.compare', 'Canonical.Quartic.Placement.back_of_passage', 'Canonical.Quartic.place', 'Canonical.Quartic.odd_from_operator', 'Canonical.Quartic.three_from_operator', 'Seeds.Pairing.adj', 'Seeds.Pairing.Part.primary_full', 'Seeds.Pairing.Part.cross']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.read_all"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.skew_expansion","PowerSectors.Desc.signs"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.first_sum"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.tested_coefficient"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.cancel_turns"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.same_grade","PowerSectors.Desc.return_read"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.on_rectangle","PowerSectors.Desc.support_from_weights"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.return_span"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ordinary_skew"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.first_axis"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.middle_sum","PowerSectors.Desc.ordered_live"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.realized_intertwiners","PowerSectors.Desc.genuine_live"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['Seeds.Pairing.Arrows.full_live', 'Seeds.Pairing.Arrows.adjacent', 'Seeds.Pairing.six', 'Seeds.Old.primary', 'Seeds.Old.old_local', 'Seeds.Old.live', 'Seeds.Old.lands', 'Seeds.Six.adjacent', 'Seeds.Six.first_current', 'Canonical.Static.Data.Realized.sound']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.common_form","PowerSectors.Desc.fixed_tests"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.last_sum"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.finite_test"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.return_equals_vertical","PowerSectors.Desc.return_equals_modes"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.all_modes","PowerSectors.Desc.all_support"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.axis_pair"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.axis_product"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.outgoing_live","PowerSectors.Desc.outgoing_support"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.outgoing_axis","PowerSectors.Desc.outgoing_span"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Recovery.read_pair"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['Canonical.Static.Data.Realized.image', 'Canonical.Static.Data.Realized.complete', 'Canonical.Quartic.Placement.static_iff', 'Canonical.Quartic.Placement.compare_static', 'Canonical.Quartic.Placement.compare_either', 'Seeds.Old.Base.all_old', 'Canonical.Quartic.Reading.exact_test', 'Canonical.Quartic.Reading.compare', 'Canonical.Quartic.three_from_two_arrows']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.normalized_returns"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.half_support","PowerSectors.Desc.RowProducts.spans"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.finite_window"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.RowProducts.directions"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Recovery.eval_bounded","Fractional.Recovery.weight_stop"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.RowProducts.reader","PowerSectors.Desc.Reader.component"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.Reader.block_forced","PowerSectors.Desc.Reader.block_grade"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.zeroTwist"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.Reader.interior_grade","PowerSectors.Desc.Reader.interior_cut","PowerSectors.Desc.Reader.interior_forced"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.RowProducts.axis_grid"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.RowProducts.project_pair"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.first_column","PowerSectors.Desc.first_column_product"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.reverse_sum"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.Reader.residue"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.Reader.charged_support"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.Reader.test_support","PowerSectors.Desc.Reader.probe_stop"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.flipped_iterate"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.reverse_fixed","PowerSectors.Desc.neutral_step"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.neutral_expand"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.Reader.fixed_test"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.Reader.fixed_action"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.original_row","PowerSectors.Desc.original_projection"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.all_rows"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['Canonical.Static.Data.Realized.window', 'Canonical.Quartic.quiet_window', 'Seeds.Six.split_square', 'CyclicFinite.compose', 'CyclicFinite.index', 'CyclicFinite.vanish_binomial', 'CyclicFinite.orders', 'CyclicFinite.product', 'CyclicFinite.cancel', 'CyclicFinite.propagate', 'CyclicFinite.torsion', 'CyclicFinite.uniform', 'CyclicFinite.generated', 'CyclicFinite.moving', 'CyclicFinite.row_bound', 'CyclicFinite.prime', 'CyclicFinite.simple_copy', 'CyclicFinite.restrict', 'CyclicFinite.strong_copy', 'CyclicFinite.descend', 'CyclicFinite.fixed', 'Seeds.Six.square_window']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.fixed_diag","PowerSectors.Desc.ReturnGrid.Column.arrow_weight"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.energy","PowerSectors.Desc.ReturnGrid.Column.shift"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.asTwist"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.fixed_jacobi"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.unprojected"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.forced","PowerSectors.Desc.ReturnGrid.Column.realization_iff"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.firstEquiv","PowerSectors.Desc.ReturnGrid.first_single"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.first_product","PowerSectors.Desc.ReturnGrid.firstModule"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.faithful_vector"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.vacuum_fixed"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.output_injective","PowerSectors.Desc.ReturnGrid.output_range"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.forward_expand"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.lift_return"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.return_test"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.exact_returns","PowerSectors.Desc.ReturnGrid.Column.compatible_iff"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.isolate"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.irreducible"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.spin","PowerSectors.Desc.ReturnGrid.Column.implement"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.selected"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.lowest"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.projection_action"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.reverse_sector","PowerSectors.Desc.ReturnGrid.reverse_reduction"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.terminal_after_fixed"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.fixed_first","PowerSectors.Desc.ReturnGrid.Column.fixed_second"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.mixed_left","PowerSectors.Desc.ReturnGrid.Column.mixed_right"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Canonical.Quartic.middle_return","Canonical.Quartic.middle_recognizes"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Jet.split","Fractional.Jet.select"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.focus_below","PowerSectors.Desc.ReturnGrid.Column.separate"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Jet.up","Fractional.Jet.down"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Jet.inner","Fractional.Jet.outer"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Native.add_identity"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Native.sides"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Native.reverse_sum"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Native.derivative"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Native.full"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Jet.finish_outer","Fractional.Jet.finish_inner"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Native.project","Fractional.Native.one_of_identity"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.ordered_iff","PowerSectors.Desc.ReturnGrid.reverse_of_ordered"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.projected_iff"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Canonical.Quartic.ordered_middle"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Jet.flip_three"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.translated","Fractional.Residue.slide"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.nested","Fractional.Residue.reverse_wrap"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.word_box","Fractional.Residue.tree_box"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.first"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.unwrap"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.balance"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.second"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.inner_slide"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.deep"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.propagate"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.moving_iff","PowerSectors.Desc.ReturnGrid.Column.compatible_moving","PowerSectors.Desc.ReturnGrid.reverse_of_moving"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Canonical.Quartic.moving_middle"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.lower_out_pow"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.read_out"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.lowered_pair"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.quarter_sum"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.exchange_four"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.primary_skew"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.contract_sum"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.exchange_fixed"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.horizontal_fixed"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.fold_four"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Products.phase_induction"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Jet.raise","Fractional.Jet.moment"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Jet.outer_deriv","Fractional.Jet.inner_deriv","Fractional.Jet.first_iterate","Fractional.Jet.second_iterate"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.moving_four"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.neutral_pull","PowerSectors.Desc.io_translate"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ordered_add_v","PowerSectors.Desc.fused_add_v"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ordered_y","PowerSectors.Desc.ordered_w","PowerSectors.Desc.fused_y","PowerSectors.Desc.fused_w"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.PairMatch.dy","PowerSectors.Desc.PairMatch.dw"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.primary_fits"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Jet.seven","Fractional.Jet.successor_two"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.inserted_fits"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['Canonical.Quartic.old_strong', 'Canonical.Quartic.leech_window', 'Seeds.Model.finite', 'Seeds.Model.local_piece', 'Seeds.Model.local_old', 'Seeds.Model.live', 'Seeds.Model.arrows', 'Seeds.Model.window', 'Canonical.Quartic.Diagram.cutoff', 'Canonical.Quartic.three_from_fusion', 'OppositeTensor.iso', 'OppositeTensor.scalar', 'OppositeTensor.coprime', 'OppositeTensor.Phases.strong', 'OppositeTensor.Phases.period', 'OppositeTensor.Phases.join', 'OppositeTensor.Phases.central_of_coprime', 'OppositeTensor.Phases.join_strong', 'OppositeTensor.Phases.first_mul', 'OppositeTensor.Phases.second_mul', 'Channels.glue', 'Channels.shift_sum', 'Channels.residue', 'Channels.Matches.translate_by', 'Channels.bounds', 'Channels.identity_iff', 'Channels.jacobi', 'Channels.Chart.combine', 'Channels.continue_ray', 'Channels.product_regular', 'Channels.iterate_regular', 'Channels.reversed', 'Channels.binomial_turn', 'Channels.matches_of_regular', 'Channels.Reversed.turn', 'Channels.match_ordered', 'Channels.jacobi_of_reads', 'Channels.Path.read', 'Channels.of_reads', 'Channels.Skew.reversed', 'Channels.integral', 'Channels.Arrow.matched', 'Channels.Arrow.homogeneous', 'Channels.Arrow.jacobi', 'OppositeTensor.Phases.field_ne', 'OppositeTensor.Phases.on_int', 'OppositeTensor.Phases.associated', 'Channels.weight_coset', 'Channels.common_coset', 'Channels.Arrow.commute', 'Seeds.Model.adjacent', 'Seeds.Model.ground', 'Seeds.Model.high', 'OppositeTensor.Phases.jacobi', 'OppositeTensor.Phases.mixed', 'OppositeTensor.Phases.induced_assoc', 'OppositeTensor.Phases.loop_induced', 'OppositeTensor.Phases.monodromy_add', 'Channels.eigen_support', 'Channels.weight_phase', 'OppositeTensor.Phases.no_square', 'OppositeTensor.Phases.adjacent', 'Canonical.Quartic.odd_from_tensor', 'Canonical.Quartic.three_from_tensor', 'OppositeTensor.Phases.Orbit.jacobi', 'OppositeTensor.Phases.action_ne', 'OppositeTensor.Phases.character_pow', 'OppositeTensor.Phases.action_jacobi', 'RowSum.internal', 'RowSum.finite', 'RowSum.lower', 'Channels.Split.single', 'Channels.Split.truncated', 'Channels.Identity.first', 'Channels.Identity.second', 'Channels.Identity.last', 'Channels.Split.on_pieces', 'Channels.Split.assemble', 'Channels.phase_index', 'Channels.transport', 'OppositeTensor.Phases.Returns.exact_return', 'OppositeTensor.Phases.Returns.assoc', 'OppositeTensor.Phases.RawReturns.make', 'OppositeTensor.Phases.onto_of_live', 'OppositeTensor.Phases.Returns.interior_phase', 'OppositeTensor.Phases.Returns.exact_op', 'OppositeTensor.Phases.Axis.ordinary', 'OppositeTensor.Phases.Axis.vacuum', 'OppositeTensor.Phases.Axis.twisted', 'OppositeTensor.Phases.Returns.twisted', 'OppositeTensor.Phases.Returns.compatible', 'Channels.restrict_arrow', 'OppositeTensor.Phases.OrdinaryReturns.prescribed', 'PowerSectors.Desc.ReturnGrid.Column.moving_of_tensor']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.pair_vector"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Recovery.recover_diagonal"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.io_D","PowerSectors.Desc.io_H"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ordered_grid"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ordered_test_D"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.fused_test_D"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    if "MonsterRoute.PowerSectors.Desc.matched_rows" not in names:
        raise SystemExit("Missing matched_rows axiom report")
    for name in ["PowerSectors.Desc.ordered_total_D","PowerSectors.Desc.fused_total_D"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.TestsAll.translate"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.source_fits"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.descendant_fits"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.Reader.decode_pair"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.RowProducts.ordered"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.base_read","PowerSectors.Desc.ReturnGrid.probe_alignment"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.out_cut"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.original_order"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.Late.one","Fractional.Residue.late_of_one","Fractional.Residue.Late.add"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.Residue.Late.source"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.original_arrow"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.base_order"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.base_late"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.compatible_interior"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.restrict_inner"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.Column.distinct_iff","PowerSectors.Desc.ReturnGrid.reverse_two"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Canonical.two_way","Canonical.sign_to_leech","Canonical.sign_edge"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["PowerSectors.Desc.ReturnGrid.reverse_of_distinct","Canonical.Quartic.distinct_middle"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Canonical.sign_class_return","Canonical.sign_class_iff"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["DoubleCover.extension_data"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Canonical.leech_iff_sign","Canonical.nonfricke_iff_sign"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['OppositeTensor.Realization.model_of_arrow', 'Fractional.simple_bottom', 'Fractional.Column.retain_free', 'Canonical.HalfRead.extract', 'Canonical.identify_partial', 'Canonical.identify_half', 'OppositeTensor.Phases.pointed', 'OppositeTensor.Phases.Axis.aligns', 'OppositeTensor.Phases.Axis.induce', 'Canonical.ZhuTest.lift_vacuum', 'Canonical.ZhuTest.BottomSpace.atom', 'Canonical.ZhuTest.vacuum_in_bottom', 'Canonical.ZhuTest.quotient_empty', 'Canonical.ZhuTest.ordinary_regular', 'Canonical.admits_of_model', 'Canonical.plus_from_models', 'PowerSectors.Desc.ReturnGrid.Column.aligned', 'PowerSectors.Desc.ReturnGrid.Column.phase_num', 'PowerSectors.Desc.ReturnGrid.Cells.restrict', 'PowerSectors.Desc.ReturnGrid.Cells.sample', 'PowerSectors.Desc.ReturnGrid.Column.moving_of_cells', 'PowerSectors.Desc.ReturnGrid.Column.simple', 'PowerSectors.Desc.ReturnGrid.Column.actualCells', 'PowerSectors.Desc.ReturnGrid.SourceAxis.contains', 'PowerSectors.Desc.ReturnGrid.SourceAxis.respects', 'PowerSectors.Desc.ReturnGrid.Column.return_to_source', 'PowerSectors.Desc.ReturnGrid.Column.moving_of_axes', 'Canonical.Quartic.tensor_middle']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.collision"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.spread"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.change_iterate"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.right_change"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.left_change"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.transfer"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.transpose_pair"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.adjoint"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.whole"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['OppositeTensor.Phases.Axis.aligns', 'OppositeTensor.Phases.Axis.induce', 'Canonical.ZhuTest.vacuum_regular', 'Products.product_of_iterate', 'Products.iterate_of_product', 'Products.Clifford.Translations.atom', 'Products.Clifford.Graded.atom', 'Products.Clifford.Atom.simple', 'Products.Clifford.Graded.link', 'Products.Clifford.Graded.regular', 'Fractional.Column.Line.graded', 'OppositeTensor.SimpleScalars.Pair.period', 'OppositeTensor.Phases.primitive_pair', 'OppositeTensor.Phases.hits_unit', 'Canonical.Quartic.Reading.regular', 'Canonical.Quartic.Reading.compare_orbit', 'OppositeTensor.Phases.Axis.CentralFields.weak', 'OppositeTensor.Phases.Axis.CentralFields.has_vacuum', 'OppositeTensor.OrdinaryComparison.linked', 'OppositeTensor.Phases.pull_onto', 'OppositeTensor.OrdinaryComparison.exhausts', 'OppositeTensor.OrdinaryComparison.integral_orbit', 'Canonical.Quartic.odd_from_transverse', 'Canonical.Quartic.three_from_transverse', 'Fractional.CyclicQuotient.sample']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.truncation","Opposite.energy"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.dualTwist"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.dual_simple"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.inverse_equiv","Opposite.identify","Opposite.Identification.hom"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.Identification.partner","Opposite.skew_vacuum","Opposite.pole"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.singular","Opposite.normalized_pole","Opposite.fricke_poles"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.short_in","Opposite.reads_one"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.every_pair"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['Canonical.Quartic.odd_from_transverse', 'Canonical.Quartic.three_from_transverse', 'OppositeTensor.Phases.Axis.generates', 'OppositeTensor.Phases.Axis.spectrum', 'OppositeTensor.Phases.Axis.covering_sample', 'OppositeTensor.Phases.Axis.weight_char', 'OppositeTensor.Phases.Axis.integral_only', 'OppositeTensor.Phases.Axis.read_at', 'Fractional.enlarge']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.pull_pair","Opposite.pull_act"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.project_total","Opposite.cell_scalar"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['OppositeTensor.Phases.Axis.read_at', 'RowSum.weak', 'RowSum.Ground.stress', 'RowSum.Ground.embeddings', 'RowSum.Ground.supplied', 'Canonical.Quartic.reading', 'RowSum.ground_of_unit', 'OppositeTensor.Phases.transverse_of_pair', 'OppositeTensor.Phases.integral_all', 'OppositeTensor.Phases.Axis.known_pair']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.calibrate"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.aligned"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.extension_value"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.rotate_pair","Opposite.opposite_phases"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.twist_change"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.product_phase"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.extend_returns"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.grid_opposites"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.compatible_poles","Opposite.realized_poles"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.dot_eq","Opposite.charged_support"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Opposite.charged_lead"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['OppositeTensor.Phases.Axis.calibrate', 'OppositeTensor.Phases.Axis.positive_of_pair', 'OppositeTensor.Phases.Axis.first_of_pair', 'OppositeTensor.Phases.subaxis', 'OppositeTensor.Phases.tensor_integral', 'Canonical.Quartic.old_read', 'Canonical.Quartic.axis_from_read', 'Canonical.Quartic.join_reads', 'Canonical.Quartic.place_join', 'Canonical.Quartic.plus_models', 'Canonical.Quartic.realize', 'Canonical.Quartic.odd_from_ordinary']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.highest","Oscillators.creates","Oscillators.erases","Oscillators.same","Oscillators.different"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.put_injective","Oscillators.peak_exact"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.heisenberg"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.current_cut","Oscillators.current_peak"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.exactly","Oscillators.residue_label"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Canonical.Quartic.separates","Canonical.Quartic.odd_from_fixed_comparison","Canonical.Quartic.three_from_fixed_comparison"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.place_exact","Oscillators.integral_cell"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.ordinary_at","Oscillators.twisted_at"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.neutral_at","Oscillators.moving_at","Oscillators.axis_read"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.insert_action","Oscillators.insert_peak"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.neutral_exists","Oscillators.OnRoom.placed_grade"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.finite_words","Oscillators.degree_add"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['OppositeTensor.Pieces.axis', 'OppositeTensor.Pieces.onto', 'OppositeTensor.Ordinary.Image.iso', 'OppositeTensor.Ordinary.total', 'OppositeTensor.Ordinary.Lift.onto', 'OppositeTensor.Ordinary.Lift.presents', 'Canonical.Quartic.from_ungraded', 'OppositeTensor.Ordinary.pull_assoc', 'AmbientSeries.equal', 'Canonical.Quartic.odd_from_ungraded', 'Canonical.Quartic.three_from_ungraded']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.axis_neutral","Oscillators.axis_level"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.give_summands"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.build_pair"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.input_exists","Oscillators.axis_of_room","Oscillators.full_of_room"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ['OppositeTensor.linearScalars', 'OppositeTensor.Ordinary.Full.vacuum_iff', 'OppositeTensor.Ordinary.Dictionary.assoc', 'OppositeTensor.Ordinary.Dictionary.comparison', 'OppositeTensor.Ordinary.Dictionary.models', 'Canonical.Quartic.ungraded_of_tensor', 'AmbientSeries.agreement', 'AmbientSeries.complex_agreement', 'OppositeTensor.Ordinary.Restriction.product', 'OppositeTensor.Ordinary.Restriction.exchange', 'OppositeTensor.Ordinary.Correspondence.dictionary', 'OppositeTensor.Ordinary.Restriction.algebra', 'OppositeTensor.Ordinary.HasCorrespondence.tensor', 'Canonical.Quartic.odd_by_comparison', 'Canonical.Quartic.odd_by_strong', 'Canonical.Quartic.three_by_strong']:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.pure_grade","Oscillators.independent","Oscillators.internal_grade","Oscillators.live_box","Oscillators.negative_grade","Oscillators.finite_inside","Oscillators.finite_grade","Oscillators.neutral_grade","Oscillators.vacuum_line"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.grow_step","Oscillators.grow_induction","Oscillators.right_ground","Oscillators.right_create","Oscillators.right_unique","Oscillators.right_cut","Oscillators.right_grade","Oscillators.right_live"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.current_grade","Oscillators.sectors_sum","Oscillators.sector_off","Oscillators.sector_grade","Oscillators.stress_grade","Oscillators.stress_sector","Oscillators.fixed_unit","Oscillators.Laws.conformal","Oscillators.Laws.on_room"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Ordinary.Dictionary.all_arrows","OppositeTensor.Ordinary.Dictionary.all_simples","OppositeTensor.Ordinary.Dictionary.axis_of_extension","PowerSectors.Desc.ReturnGrid.reverse_every","PowerSectors.Desc.ReturnGrid.aligned_generator","PowerSectors.Desc.ReturnGrid.joint_from_tensor","PowerSectors.Desc.ReturnGrid.reverse_from_tensor"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.dressModes","Oscillators.dressed_cut","Oscillators.bare_fixed","Oscillators.paired_cut","Oscillators.paired_eq","Oscillators.paired_live","Oscillators.series_grade","Oscillators.paired_grade"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Oscillators.Sides.normal","Oscillators.Sides.normal_comm","Oscillators.Sides.extend","Oscillators.Sides.extend_create","Oscillators.Sides.extend_unique"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.diagonal","Torsion.no_deeper","Torsion.polar_part"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.vacuum_sum","Torsion.cancel_phase","Torsion.branch_sum","Torsion.opposite","Torsion.per_unit","Torsion.forced_pole"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.upper_primitive"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.row_S","Torsion.row_T"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.periodic_primitive","Torsion.zero_period"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.pairing_hol","Torsion.pairing_S","Torsion.pairing_T","Torsion.pairing_period"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.mean_zero","Torsion.mean_tail","Torsion.wave_add","Torsion.mean_wave","Torsion.mean_series"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.geometric_mean","Torsion.horizontal_mean","Torsion.moving_mean","Torsion.prime_residue","Torsion.quiet_polar_spectrum"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.Characters.depth","Torsion.Characters.all_negative","Torsion.Characters.trace_data","Torsion.Characters.opposite_mult"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.lattice_hasSum","Torsion.shift_lattice","Torsion.lattice_T","Torsion.lattice_S"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.nome_mem","Torsion.wave_eval","Torsion.wave_tail"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.choose_lifts","Torsion.section_T","Torsion.section_S","Torsion.section_weight"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.geom_sum","Torsion.stripped_hol","Torsion.lambert_sum","Torsion.lambert_head"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.strip_exp","Torsion.grouped","Torsion.paired_lines"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.lambert_order","Torsion.lambert_low"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.strip_geom","Torsion.strip_lift"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.model_hol","Torsion.model_center","Torsion.model_moving"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.off_center","Torsion.lattice_model","Torsion.section_hol"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.scalar_hol","Torsion.scalar_T","Torsion.scalar_line"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.Spectrum.grades","Torsion.quiet_of_embedding"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.restriction_data","Torsion.torsion_sections","Torsion.quiet_prime"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Canonical.insertion_S"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.reflecting_dimension","Torsion.reflecting_weight","Torsion.Grades.integral","Torsion.scalar_poles"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.module_sum","Torsion.module_series","Torsion.Spectrum.series"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.Tests.linear"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.coordinates","Three.determine"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.span_tests"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.Spectrum.inversion","Torsion.prime_current"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.recover","Torsion.sum_row"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.from_axis"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.TestLaw.relations"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.heat_decreases","Torsion.vacuum_limit"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.pair_table","Three.point_table","Three.graph_table"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.probes","Three.separate"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.common_label"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.simultaneous"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Torsion.excess_change","Torsion.row_limit","Torsion.force_S"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.point_separates","Three.point_spans"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.distinguish"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.probes_of_span"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.Terms.Sums.product","Three.pieces_sum","Three.read_grades"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.Block.tr_tensor","Three.BlocksAt.trace"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.actual_vacuum","Three.actual_T","Three.actual_tests"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.Realized.invert","Three.Extensions.laws"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.altK_column","Three.altK_detect","Three.additive_of_altK"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.mix_span","Three.mix_right","Three.mix_permutation"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.derived_inversion","Three.current_from_extensions"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.mixed_table","Three.Cube.label"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.normalized_of_label","Three.cube_S","Three.cube_dimension"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.Layers.terms_product","Three.single_sum","Three.Decomposition.realized"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.include_square","Three.SourceSum.formal","Three.SourceSum.read","Three.source_realized"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.perpendicular3","Three.integral3","Three.finite3"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.multiplicities","Fusion.translated"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.cube_traces","Three.graded_cube_S","Three.graded_cube_current"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.vacuum_column","Fusion.split_entry"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.align3","Three.TensorCube.grades","Three.reflecting_line"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Three.integral_weights","Three.cyclic_selection"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.ArrayData.complete","Fusion.ArrayData.vacuum","Fusion.ArrayData.nice","Fusion.ArrayData.pinned"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.Pinned.fusion_laws","Fusion.dimension_one"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.Pinned.axis","Fusion.Pinned.normalized"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.grade_spec","OppositeTensor.Grade.multiply","OppositeTensor.Grade.powers","OppositeTensor.Grade.grade_pow"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.tensor","OppositeTensor.Grade.induced"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.modular_word","Fusion.diagonal_of_commuting","Fusion.vacuum_of_preserves_T"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.total","OppositeTensor.Grade.eigen","OppositeTensor.Grade.through","OppositeTensor.Grade.square"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.action","OppositeTensor.Grade.cancel_phase"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.descend","OppositeTensor.Grade.translate","OppositeTensor.Grade.shift","OppositeTensor.Grade.assemble"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.Pinned.translation","Fusion.normalized"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.split_all"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["WeightTransfer.mode_zero"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["WeightTransfer.translation_zero","WeightTransfer.vacuum","WeightTransfer.restrict"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fractional.pad_sample","Fractional.positive_power"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.contract_project"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.neutral_lift","OppositeTensor.Grade.vacuum_split"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.horizontal"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["WeightTransfer.nice_source","WeightTransfer.nice_fixed"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["LogRestriction.image","LogRestriction.quotient_generated"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["LogRestriction.sub"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["LogRestriction.point_generated"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.fixed_part","OppositeTensor.Grade.delta","OppositeTensor.Grade.move_to_zero"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.Cyclic.pieces","OppositeTensor.Grade.Cyclic.split"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Grade.from_group"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.RowData.reflected","Fusion.RowData.transpose_S","Fusion.RowData.first_col","Fusion.RowData.independent"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.RowData.Translation.change_column","Fusion.RowData.Translation.grade"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["CyclicFinite.identity_rational","CyclicFinite.rational_copy","CyclicFinite.onto_unit"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.RowData.Axis.neutral","Fusion.RowData.Axis.occupied"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.RowData.invertible","Fusion.RowData.Translation.compose","Fusion.RowData.Translation.rate"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.RowData.Translation.quadratic","Fusion.RowData.Axis.primitive"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.source_natural","Fusion.Pinned.indicator"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.RowData.Axis.bijective","Fusion.RowData.Axis.twist","Fusion.RowData.Axis.torsion","Fusion.RowData.Axis.split"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.RowHuang.huang","Fusion.Pinned.rows"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.RowData.live","Fusion.RowData.horizontal"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.RowData.Axis.normal","Fusion.RowData.Axis.table"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.ArrayData.channel","Fusion.actual_table"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.complete_row"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["SourcePhases.all_live","SourcePhases.simple","SourcePhases.family"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["SourcePhases.decomposition","SourcePhases.generator","SourcePhases.vacuum"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["SourcePhases.two_columns","SourcePhases.distinct"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Phases.shift_assoc","OppositeTensor.Phases.shift_character"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["SimpleOrbit.twisted","SimpleOrbit.covering_sample"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["SourcePhases.sample_at","SourcePhases.some_power","SourcePhases.nice","Fusion.first_test","SourcePhases.generator_sample"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["OppositeTensor.Ordinary.Correspondence.only_target","OppositeTensor.Ordinary.Correspondence.off","OppositeTensor.Ordinary.piece_eq","OppositeTensor.Ordinary.presentation","OppositeTensor.Ordinary.only_next","OppositeTensor.Ordinary.source_integral","OppositeTensor.Ordinary.translates","OppositeTensor.Ordinary.from_ordinary"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["Fusion.rows_of_eigen"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    for name in ["LogRestriction.epic","LogRestriction.nontrivial_of_id","LogRestriction.balanced","LogRestriction.complete"]:
        if "MonsterRoute." + name not in names:
            raise SystemExit(f"Missing axiom report for {name}")
    if mode in {"mirror", "cfsg"}:
        for name in ("sharp_of_generation", "full_of_generation"):
            if "MonsterRoute.Canonical." + name not in names:
                raise SystemExit(f"Missing group adapter report for {name}")
    if mode == "cfsg" and "MonsterRoute.sharp_with_monster" not in names:
        raise SystemExit("Missing sharp Monster theorem in the CFSG report")
    if mode == "cfsg" and "MonsterRoute.canonical_route_with_monster" not in names:
        raise SystemExit("Missing named Monster theorem in the CFSG report")
print(f"Checked {len(checked)} modules and {len(entries)} printed axiom lists ({mode}).")
