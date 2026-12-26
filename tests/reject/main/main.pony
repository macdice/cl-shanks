use "../lib"
actor Main
  new create(env: Env) =>
    env.out.print("this must not run")
    Lib.go()
