module auth_c3_bench;

import foundation::auth;
import std::core::string;
import std::encoding::hex;
import std::hash::hmac;
import std::hash::sha256;

ulong bench_sink @local;

TokenKeys* token_keys @local;
String valid_session_token @local;
String valid_reset_envelope @local;
String valid_argon2_hash @local;
String hmac_manifest @local;
String hmac_signature @local;
String hmac_secret @local;
char[64] cmp_left @local;
char[64] cmp_right @local;

alias bench_hmac_sha256 = hmac::hash{Sha256, 32, 64};

fn void setup_auth_benchmarks() @init
{
	set_benchmark_module_warmup_iterations("auth_c3_bench", 5);
	set_benchmark_module_max_iterations("auth_c3_bench", 10000);
	set_benchmark_func_iterations("auth_c3_bench::create_session_token", 20000);
	set_benchmark_func_iterations("auth_c3_bench::verify_session_token", 50000);
	set_benchmark_func_iterations("auth_c3_bench::constant_time_compare_64b", 100000);
	set_benchmark_func_iterations("auth_c3_bench::verify_hmac_signature", 50000);
	set_benchmark_func_iterations("auth_c3_bench::sign_reset_link_secret", 20000);
	set_benchmark_func_iterations("auth_c3_bench::verify_reset_link_secret", 20000);
	set_benchmark_func_iterations("auth_c3_bench::argon2id_hash_password", 5);
	set_benchmark_func_iterations("auth_c3_bench::argon2id_verify_password", 5);

	token_keys = auth::create_the_token_keys("bench-signing-key-0123456789abcdef0123456789abcdef");
	@pool()
	{
		if (try created = auth::create_the_session_token(token_keys, 42, 7))
		{
			valid_session_token = created.copy(mem);
		}
		valid_reset_envelope = auth::sign_the_reset_link_secret(auth::get_the_current_time() + 3600, "reset-link-secret-0123456789abcdef").copy(mem);
		if (try hashed = auth::create_the_password_hash("correct-horse-battery-staple"))
		{
			valid_argon2_hash = hashed.copy(mem);
		}
		hmac_secret = "webhook-hmac-secret-0123456789abcdef";
		hmac_manifest = "t=1709209845,v1=bench-payload-manifest-for-verification";
		char[32] mac = bench_hmac_sha256(hmac_secret, hmac_manifest);
		hmac_signature = hex::tencode(mac[..]).copy(mem);
	};

	for (sz i = 0; i < 64; i++)
	{
		cmp_left[i] = (char)(0x41 + (i % 26));
		cmp_right[i] = cmp_left[i];
	}
}

fn void create_session_token() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		if (try tok = auth::create_the_session_token(token_keys, 42, 7))
		{
			acc += (ulong)tok.len;
		}
	};
	@volatile_store(bench_sink, acc);
}

fn void verify_session_token() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		Session session = {};
		if (auth::check_the_session_token(token_keys, valid_session_token, &session))
		{
			acc += (ulong)session.client_id + (ulong)session.token_version;
		}
	};
	@volatile_store(bench_sink, acc);
}

fn void constant_time_compare_64b() @benchmark
{
	ulong acc = bench_sink;
	if (auth::compare_the_bytes_in_constant_time(cmp_left[..], cmp_right[..]))
	{
		acc += 1;
	}
	@volatile_store(bench_sink, acc);
}

fn void verify_hmac_signature() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		if (auth::check_if_the_hmac_signature_text_matches(hmac_manifest, hmac_signature, hmac_secret))
		{
			acc += 1;
		}
	};
	@volatile_store(bench_sink, acc);
}

fn void sign_reset_link_secret() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		String env = auth::sign_the_reset_link_secret(1900000000L, "reset-link-secret-0123456789abcdef");
		acc += (ulong)env.len;
	};
	@volatile_store(bench_sink, acc);
}

fn void verify_reset_link_secret() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		if (auth::check_if_the_reset_link_secret_matches(valid_reset_envelope, "reset-link-secret-0123456789abcdef"))
		{
			acc += 1;
		}
	};
	@volatile_store(bench_sink, acc);
}

fn void argon2id_hash_password() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		if (try hashed = auth::create_the_password_hash("correct-horse-battery-staple"))
		{
			acc += (ulong)hashed.len;
		}
	};
	@volatile_store(bench_sink, acc);
}

fn void argon2id_verify_password() @benchmark
{
	ulong acc = bench_sink;
	@pool()
	{
		PasswordVerdict verdict = auth::check_the_password("correct-horse-battery-staple", valid_argon2_hash);
		if (verdict.current_matches)
		{
			acc += 1;
		}
	};
	@volatile_store(bench_sink, acc);
}
